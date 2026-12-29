#!/usr/bin/env python3
"""洋的空间服务器：静态文件 + 《弈境·五子棋》WebSocket 联机后端。

纯 Python 标准库。HTTP 静态服务目录为脚本所在目录；
WebSocket 路径 /ws，房间管理与落子校验都在服务器端（权威校验：
轮次、禁覆盖、坐标合法、五连判定）。新版客户端（lite）走棋只收
增量 delta，全量状态只在加入/重连/悔棋/重开时发；旧客户端仍收全量。
每连接独立发送队列+写线程：走棋高优先级、语音分片低优先级，
慢连接/大语音不再阻塞全局锁和其他房间。
客人/房主凭 token 同码重连恢复对局。
端口读环境变量 PORT，默认 27150。
"""
import base64
import hashlib
import json
import mimetypes
import os
import secrets
import socket
import struct
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import unquote, urlparse

ROOT = os.path.dirname(os.path.abspath(__file__))
PORT = int(os.environ.get("PORT", "27150"))
N = 15
EMPTY, BLACK, WHITE = 0, 1, 2
CODE_CHARS = "ABCDEFGHJKMNPQRSTUVWXYZ23456789"
ROOM_TTL = 6 * 3600  # 房间空置 6 小时回收
MAX_FRAME = int(2.5 * 1024 * 1024)  # 容纳旧版语音帧；新版语音分片 48KB
VOICE_CHUNK = 48 * 1024  # 语音分片大小，走棋可插队到分片之间


# ---------------- 棋局逻辑（与前端 GomokuCore 一致） ----------------
def new_board():
    return [[EMPTY] * N for _ in range(N)]


def check_win(board, x, y, color):
    for dx, dy in ((1, 0), (0, 1), (1, 1), (1, -1)):
        line = [(x, y)]
        for s in (1, -1):
            i = 1
            while i < 5:
                nx, ny = x + dx * i * s, y + dy * i * s
                if not (0 <= nx < N and 0 <= ny < N) or board[ny][nx] != color:
                    break
                if s == 1:
                    line.append((nx, ny))
                else:
                    line.insert(0, (nx, ny))
                i += 1
        if len(line) >= 5:
            idx = line.index((x, y))
            start = max(0, min(idx, len(line) - 5))
            return [[a, b] for a, b in line[start:start + 5]]
    return None


class Room:
    def __init__(self, code, host_color):
        self.code = code
        self.host_color = host_color if host_color in (BLACK, WHITE) else BLACK
        self.reset()
        self.host_token = secrets.token_hex(8)
        self.guest_token = None
        self.host_conn = None
        self.guest_conn = None
        self.seq = 0
        self.updated = time.time()

    def reset(self):
        self.board = new_board()
        self.moves = []
        self.turn = BLACK
        self.over = False
        self.winner = 0
        self.win_line = None
        self.last_move = None

    def color_of(self, role):
        if role == "host":
            return self.host_color
        return WHITE if self.host_color == BLACK else BLACK

    def state(self):
        return {
            "t": "state", "code": self.code, "board": self.board,
            "moves": self.moves, "turn": self.turn, "over": self.over,
            "winner": self.winner, "winLine": self.win_line,
            "hostColor": self.host_color, "lastMove": self.last_move,
            "hostOnline": self.host_conn is not None,
            "guestOnline": self.guest_conn is not None,
            "guestJoined": self.guest_token is not None,
            "seq": self.seq,
            "ts": int(time.time() * 1000),
        }

    def delta(self, move):
        return {"t": "move-delta", "code": self.code, "move": move,
                "turn": self.turn, "over": self.over, "winner": self.winner,
                "winLine": self.win_line, "lastMove": self.last_move,
                "hostOnline": self.host_conn is not None,
                "guestOnline": self.guest_conn is not None,
                "guestJoined": self.guest_token is not None,
                "movesCount": len(self.moves),
                "seq": self.seq, "ts": int(time.time() * 1000)}

    def presence(self):
        return {"t": "presence", "code": self.code,
                "hostOnline": self.host_conn is not None,
                "guestOnline": self.guest_conn is not None,
                "guestJoined": self.guest_token is not None,
                "seq": self.seq, "ts": int(time.time() * 1000)}

    def apply_move(self, role, x, y):
        color = self.color_of(role)
        if self.over:
            return "对局已结束"
        if self.guest_token is None:
            return "好友还没加入"
        if self.turn != color:
            return "还没轮到你"
        if not isinstance(x, int) or not isinstance(y, int) \
                or isinstance(x, bool) or isinstance(y, bool) \
                or not (0 <= x < N and 0 <= y < N):
            return "落子位置超出棋盘"
        if self.board[y][x] != EMPTY:
            return "该位置已有棋子"
        self.board[y][x] = color
        self.moves.append({"x": x, "y": y, "color": color})
        self.last_move = {"x": x, "y": y}
        line = check_win(self.board, x, y, color)
        if line:
            self.over, self.winner, self.win_line = True, color, line
        elif len(self.moves) >= N * N:
            self.over, self.winner = True, 0
        else:
            self.turn = WHITE if color == BLACK else BLACK
        return None

    def undo(self):
        if not self.moves:
            return False
        m = self.moves.pop()
        self.board[m["y"]][m["x"]] = EMPTY
        self.turn = m["color"]
        self.over, self.winner, self.win_line = False, 0, None
        self.last_move = ({"x": self.moves[-1]["x"], "y": self.moves[-1]["y"]}
                          if self.moves else None)
        return True


ROOMS = {}
XQ_ROOMS = {}
CQ_ROOMS = {}  # 传奇世界联机房间 code -> {id: conn}
XQ_MATCH_QUEUE = []  # 随机匹配等待队列：[{conn, name, minutes, since}]
LOCK = threading.Lock()


def make_code():
    while True:
        code = "".join(secrets.choice(CODE_CHARS) for _ in range(6))
        if code not in ROOMS and code not in XQ_ROOMS:
            return code


def prune_rooms():
    now = time.time()
    dead = [c for c, r in ROOMS.items()
            if r.host_conn is None and r.guest_conn is None
            and now - r.updated > ROOM_TTL]
    for c in dead:
        del ROOMS[c]


# ---------------- WebSocket 帧 ----------------
def ws_accept_key(key):
    magic = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"
    digest = hashlib.sha1((key + magic).encode()).digest()
    return base64.b64encode(digest).decode()


def frame_bytes(payload, opcode=0x1):
    if isinstance(payload, str):
        payload = payload.encode("utf-8")
    header = bytearray([0x80 | opcode])
    ln = len(payload)
    if ln < 126:
        header.append(ln)
    elif ln < 65536:
        header.append(126)
        header += struct.pack(">H", ln)
    else:
        header.append(127)
        header += struct.pack(">Q", ln)
    return bytes(header) + payload


def send_frame(conn, payload, opcode=0x1):
    """控制帧/兼容旧调用：入高优先级队列，不直接阻塞写 socket。"""
    conn.enqueue(frame_bytes(payload, opcode), prio=0)


def send_json(conn, obj, prio=1):
    """prio 0=走棋/状态/pong, 1=普通, 2=语音分片。只入队不阻塞。"""
    try:
        conn.enqueue(frame_bytes(json.dumps(obj, ensure_ascii=False)), prio)
    except (OSError, ValueError):
        pass


def read_exact(rfile, n):
    data = b""
    while len(data) < n:
        chunk = rfile.read(n - len(data))
        if not chunk:
            raise ConnectionError("closed")
        data += chunk
    return data


def read_frame(rfile):
    """返回 (opcode, payload bytes)。支持分片组装，拒绝超大帧。"""
    payload = b""
    opcode = None
    while True:
        b1, b2 = read_exact(rfile, 2)
        fin = b1 & 0x80
        op = b1 & 0x0F
        masked = b2 & 0x80
        ln = b2 & 0x7F
        if ln == 126:
            ln = struct.unpack(">H", read_exact(rfile, 2))[0]
        elif ln == 127:
            ln = struct.unpack(">Q", read_exact(rfile, 8))[0]
        if ln > MAX_FRAME:
            raise ConnectionError("frame too large")
        mask = read_exact(rfile, 4) if masked else None
        data = read_exact(rfile, ln) if ln else b""
        if mask:
            # 快速解掩码：大帧不再逐字节 Python 循环
            rep_mask = (mask * (len(data) // 4 + 1))[:len(data)]
            data = (int.from_bytes(data, "big")
                    ^ int.from_bytes(rep_mask, "big")).to_bytes(len(data), "big") if data else data
        if op in (0x8, 0x9, 0xA):  # close/ping/pong 控制帧不分片
            return op, data
        if opcode is None:
            opcode = op
        payload += data
        if len(payload) > MAX_FRAME:
            raise ConnectionError("message too large")
        if fin:
            return opcode, payload


# ---------------- 《楚河汉界》中国象棋 ----------------
# 棋盘 9 列 x=0..8、10 行 y=0..9，y=0 黑方底线，y=9 红方底线。
# board 长度 90，index=y*9+x，空格 ''。红大写 K A B N R C P，黑小写。
XQ_MINUTES = (0, 10, 20, 30)
XQ_CHAT_MAX = 100
XQ_TEXT_MAX = 500
XQ_VOICE_MAX = 700 * 1024  # 前端 24kbps 录音，60 秒约 240KB base64，留足余量
XQ_VOICE_DUR_MAX = 60


def xq_initial_board():
    board = [""] * 90
    back = ["r", "n", "b", "a", "k", "a", "b", "n", "r"]
    for x, p in enumerate(back):
        board[x] = p
        board[9 * 9 + x] = p.upper()
    for x in (1, 7):
        board[2 * 9 + x] = "c"
        board[7 * 9 + x] = "C"
    for x in (0, 2, 4, 6, 8):
        board[3 * 9 + x] = "p"
        board[6 * 9 + x] = "P"
    return board


def xq_color(piece):
    if not piece:
        return None
    return "r" if piece.isupper() else "b"


def xq_opponent(color):
    return "b" if color == "r" else "r"


def xq_sanitize_name(name, default):
    if not isinstance(name, str):
        return default
    cleaned = "".join(ch for ch in name.strip() if ch.isprintable())[:16]
    return cleaned or default


def xq_sanitize_minutes(minutes):
    if isinstance(minutes, bool) or not isinstance(minutes, int):
        return 0
    return minutes if minutes in XQ_MINUTES else 0


def xq_pseudo_moves(board, x, y, attack=False):
    """某子的伪合法落点（不考虑走后己方将帅被攻击）。

    attack=True 时将帅额外带照面（飞将）攻击线，仅用于将军检测，
    不能作为实际走法吃掉对方将帅。
    """
    piece = board[y * 9 + x]
    if not piece:
        return []
    color = xq_color(piece)
    kind = piece.upper()
    dests = []

    def add(nx, ny):
        if 0 <= nx < 9 and 0 <= ny < 10 \
                and xq_color(board[ny * 9 + nx]) != color:
            dests.append((nx, ny))

    if kind == "R":  # 车：直线
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            nx, ny = x + dx, y + dy
            while 0 <= nx < 9 and 0 <= ny < 10:
                target = board[ny * 9 + nx]
                if not target:
                    dests.append((nx, ny))
                else:
                    if xq_color(target) != color:
                        dests.append((nx, ny))
                    break
                nx, ny = nx + dx, ny + dy
    elif kind == "C":  # 炮：隔一子吃
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            screen = False
            nx, ny = x + dx, y + dy
            while 0 <= nx < 9 and 0 <= ny < 10:
                target = board[ny * 9 + nx]
                if not screen:
                    if not target:
                        dests.append((nx, ny))
                    else:
                        screen = True
                elif target:
                    if xq_color(target) != color:
                        dests.append((nx, ny))
                    break
                nx, ny = nx + dx, ny + dy
    elif kind == "N":  # 马：走日，蹩马腿
        for dx, dy in ((1, 2), (-1, 2), (1, -2), (-1, -2),
                       (2, 1), (2, -1), (-2, 1), (-2, -1)):
            if not (0 <= x + dx < 9 and 0 <= y + dy < 10):
                continue
            leg_x = x + (dx // 2 if abs(dx) == 2 else 0)
            leg_y = y + (dy // 2 if abs(dy) == 2 else 0)
            if board[leg_y * 9 + leg_x]:
                continue
            add(x + dx, y + dy)
    elif kind == "B":  # 相/象：走田，塞象眼，不过河
        for dx, dy in ((2, 2), (2, -2), (-2, 2), (-2, -2)):
            nx, ny = x + dx, y + dy
            if not (0 <= nx < 9 and 0 <= ny < 10):
                continue
            if color == "r" and ny < 5:
                continue
            if color == "b" and ny > 4:
                continue
            if board[(y + dy // 2) * 9 + (x + dx // 2)]:
                continue
            add(nx, ny)
    elif kind == "A":  # 士：九宫内斜一格
        for dx, dy in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
            nx, ny = x + dx, y + dy
            if 3 <= nx <= 5 and ((7 <= ny <= 9) if color == "r"
                                 else (0 <= ny <= 2)):
                add(nx, ny)
    elif kind == "K":  # 将/帅：九宫内直一格（+照面攻击）
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            nx, ny = x + dx, y + dy
            if 3 <= nx <= 5 and ((7 <= ny <= 9) if color == "r"
                                 else (0 <= ny <= 2)):
                add(nx, ny)
        if attack:
            dy = -1 if color == "r" else 1
            ny = y + dy
            while 0 <= ny < 10:
                target = board[ny * 9 + x]
                if target:
                    if target.upper() == "K" and xq_color(target) != color:
                        dests.append((x, ny))
                    break
                ny += dy
    elif kind == "P":  # 兵/卒：过河前向前，过河后可横走，不能后退
        add(x, y + (-1 if color == "r" else 1))
        crossed = y <= 4 if color == "r" else y >= 5
        if crossed:
            add(x - 1, y)
            add(x + 1, y)
    return dests


def xq_in_check(board, color):
    king = "K" if color == "r" else "k"
    try:
        idx = board.index(king)
    except ValueError:
        return True
    kx, ky = idx % 9, idx // 9
    for i, piece in enumerate(board):
        if piece and xq_color(piece) != color:
            if (kx, ky) in xq_pseudo_moves(board, i % 9, i // 9, attack=True):
                return True
    return False


def xq_board_after(board, fx, fy, tx, ty):
    nb = list(board)
    nb[ty * 9 + tx] = nb[fy * 9 + fx]
    nb[fy * 9 + fx] = ""
    return nb


def xq_has_legal_move(board, color):
    for i, piece in enumerate(board):
        if not piece or xq_color(piece) != color:
            continue
        fx, fy = i % 9, i // 9
        for tx, ty in xq_pseudo_moves(board, fx, fy):
            if not xq_in_check(xq_board_after(board, fx, fy, tx, ty), color):
                return True
    return False


class XqRoom:
    def __init__(self, code, host_color, host_name, minutes):
        self.code = code
        self.host_color = host_color if host_color in ("r", "b") else "r"
        self.host_name = host_name
        self.guest_name = None
        self.minutes = minutes
        self.host_token = secrets.token_hex(8)
        self.guest_token = None
        self.host_conn = None
        self.guest_conn = None
        self.chat = []
        self.chat_seq = 0
        self.pending = None  # {kind, from} 待对方确认的请求
        self.seq = 0
        self.updated = time.time()
        self.reset_board()

    def reset_board(self):
        self.board = xq_initial_board()
        self.moves = []
        self.clock_snapshots = []  # 与 moves 平行：每步走前时钟，供悔棋恢复
        self.turn = "r"
        self.over = False
        self.winner = None
        self.reason = None
        self.last_move = None
        self.pending = None
        self.clocks = ({"r": self.minutes * 60000, "b": self.minutes * 60000}
                       if self.minutes else None)
        self.turn_started = None

    def color_of(self, role):
        if role == "host":
            return self.host_color
        return xq_opponent(self.host_color)

    def name_of(self, role):
        return self.host_name if role == "host" else self.guest_name

    def start_clock(self):
        if self.minutes and self.guest_token is not None and not self.over \
                and self.turn_started is None:
            self.turn_started = time.time()

    def settle_clock(self, now=None):
        """结算当前行棋方已用时间；返回 True 表示已超时。"""
        if not self.minutes or self.turn_started is None or self.over:
            return False
        now = time.time() if now is None else now
        elapsed_ms = int((now - self.turn_started) * 1000)
        self.clocks[self.turn] -= elapsed_ms
        self.turn_started = now
        if self.clocks[self.turn] <= 0:
            self.clocks[self.turn] = 0
            return True
        return False

    def live_clocks(self):
        if self.clocks is None:
            return None
        clocks = dict(self.clocks)
        if self.turn_started is not None and not self.over:
            elapsed_ms = int((time.time() - self.turn_started) * 1000)
            clocks[self.turn] = max(0, clocks[self.turn] - elapsed_ms)
        return clocks

    def finish(self, winner, reason):
        if self.minutes and self.turn_started is not None and not self.over:
            elapsed_ms = int((time.time() - self.turn_started) * 1000)
            self.clocks[self.turn] = max(0, self.clocks[self.turn] - elapsed_ms)
        self.turn_started = None
        self.over = True
        self.winner = winner
        self.reason = reason
        self.pending = None

    def check_color(self):
        if xq_in_check(self.board, "r"):
            return "r"
        if xq_in_check(self.board, "b"):
            return "b"
        return None

    def state(self):
        return {
            "t": "xq-state", "code": self.code, "board": list(self.board),
            "moves": [dict(m) for m in self.moves], "turn": self.turn,
            "over": self.over, "winner": self.winner, "reason": self.reason,
            "check": self.check_color(), "hostColor": self.host_color,
            "hostName": self.host_name, "guestName": self.guest_name,
            "hostOnline": self.host_conn is not None,
            "guestOnline": self.guest_conn is not None,
            "guestJoined": self.guest_token is not None,
            "lastMove": dict(self.last_move) if self.last_move else None,
            "clocks": self.live_clocks(), "minutes": self.minutes,
            "movesCount": len(self.moves), "seq": self.seq,
            "ts": int(time.time() * 1000),
        }

    def delta(self, move):
        """走棋增量：只有这一步+时钟+胜负，不带棋盘/棋谱/聊天。"""
        return {"t": "xq-move-delta", "code": self.code, "move": move,
                "turn": self.turn, "over": self.over, "winner": self.winner,
                "reason": self.reason, "check": self.check_color(),
                "lastMove": dict(self.last_move) if self.last_move else None,
                "clocks": self.live_clocks(), "minutes": self.minutes,
                "hostOnline": self.host_conn is not None,
                "guestOnline": self.guest_conn is not None,
                "guestJoined": self.guest_token is not None,
                "movesCount": len(self.moves),
                "seq": self.seq, "ts": int(time.time() * 1000)}

    def presence(self, role):
        return {"t": "xq-presence", "code": self.code,
                "hostOnline": self.host_conn is not None,
                "guestOnline": self.guest_conn is not None,
                "guestJoined": self.guest_token is not None,
                "hostName": self.host_name, "guestName": self.guest_name,
                "myName": self.name_of(role),
                "oppName": self.name_of("guest" if role == "host" else "host"),
                "seq": self.seq, "ts": int(time.time() * 1000)}

    def apply_move(self, role, fx, fy, tx, ty):
        color = self.color_of(role)
        if self.over:
            return "对局已结束"
        if self.guest_token is None:
            return "好友还没加入"
        if self.turn != color:
            return "还没轮到你"
        for v in (fx, fy, tx, ty):
            if isinstance(v, bool) or not isinstance(v, int):
                return "走子坐标不合法"
        if not (0 <= fx < 9 and 0 <= tx < 9 and 0 <= fy < 10 and 0 <= ty < 10):
            return "走子坐标超出棋盘"
        piece = self.board[fy * 9 + fx]
        if xq_color(piece) != color:
            return "只能走自己的棋子"
        if (tx, ty) not in xq_pseudo_moves(self.board, fx, fy):
            return "走法不合规则"
        nb = xq_board_after(self.board, fx, fy, tx, ty)
        if xq_in_check(nb, color):
            return "走后己方将帅会被攻击（含照面），不能这样走"
        snapshot = dict(self.clocks) if self.clocks else None
        if self.settle_clock():
            self.finish(xq_opponent(color), "超时")
            return "超时判负"
        captured = self.board[ty * 9 + tx]
        self.board = nb
        self.moves.append({"fx": fx, "fy": fy, "tx": tx, "ty": ty,
                           "piece": piece, "captured": captured})
        self.clock_snapshots.append(snapshot)
        self.last_move = {"fx": fx, "fy": fy, "tx": tx, "ty": ty}
        self.pending = None
        self.turn = xq_opponent(color)
        if not xq_has_legal_move(self.board, self.turn):
            reason = "将死" if xq_in_check(self.board, self.turn) else "困毙"
            self.finish(color, reason)
        elif self.minutes:
            self.turn_started = time.time()
        self.updated = time.time()
        return None

    def undo(self, requester_role):
        """优先回退 2 步使轮次回到请求方；步数不足时回退 1 步。"""
        if not self.moves:
            return False
        requester = self.color_of(requester_role)
        steps = 2 if (self.turn == requester and len(self.moves) >= 2) else 1
        snapshot = self.clock_snapshots[len(self.moves) - steps]
        for _ in range(steps):
            m = self.moves.pop()
            self.clock_snapshots.pop()
            self.board[m["fy"] * 9 + m["fx"]] = m["piece"]
            self.board[m["ty"] * 9 + m["tx"]] = m["captured"]
            self.turn = xq_color(m["piece"])
        if self.clocks is not None and snapshot is not None:
            self.clocks = dict(snapshot)
            for c in ("r", "b"):
                if self.clocks[c] <= 0:
                    self.clocks[c] = 60000
        self.over, self.winner, self.reason = False, None, None
        self.pending = None
        self.last_move = ({k: self.moves[-1][k] for k in ("fx", "fy", "tx", "ty")}
                          if self.moves else None)
        self.turn_started = None
        self.start_clock()
        self.updated = time.time()
        return True

    def add_chat(self, role, text=None, voice=None):
        self.chat_seq += 1
        msg = {"id": self.chat_seq, "fromRole": role,
               "name": self.name_of(role), "ts": int(time.time() * 1000)}
        if voice is not None:
            msg["voice"] = voice
        else:
            msg["text"] = text
        self.chat.append(msg)
        if len(self.chat) > XQ_CHAT_MAX:
            self.chat = self.chat[-XQ_CHAT_MAX:]
        return msg


def broadcast_xq(room, delta=None):
    """lite 客户端收增量（delta/presence），旧客户端仍收全量。
    按连接个性化 myName/oppName。发送只入队，不阻塞全局锁。"""
    room.seq += 1
    base = None
    for role, c in (("host", room.host_conn), ("guest", room.guest_conn)):
        if c is None:
            continue
        if delta is not None and getattr(c, "lite", False):
            msg = dict(delta)
            msg["seq"] = room.seq
            if msg["t"] == "xq-presence":
                msg["myName"] = room.name_of(role)
                msg["oppName"] = room.name_of(
                    "guest" if role == "host" else "host")
            send_json(c, msg, prio=0)
        else:
            if base is None:
                base = room.state()
            msg = dict(base)
            msg["seq"] = room.seq
            msg["myName"] = room.name_of(role)
            msg["oppName"] = room.name_of(
                "guest" if role == "host" else "host")
            send_json(c, msg, prio=0)


def send_xq_full(conn, room, role):
    msg = room.state()
    msg["myName"] = room.name_of(role)
    msg["oppName"] = room.name_of("guest" if role == "host" else "host")
    send_json(conn, msg, prio=0)


def send_xq_voice(conn, chat_msg):
    """语音分片低优先级发送，走棋帧可插到分片之间。旧客户端收整条。"""
    voice = chat_msg.get("voice") or {}
    data = voice.get("data") or ""
    if not getattr(conn, "lite", False) or len(data) <= VOICE_CHUNK:
        send_json(conn, {"t": "xq-chat", "msg": chat_msg}, prio=2)
        return
    chunks = [data[i:i + VOICE_CHUNK]
              for i in range(0, len(data), VOICE_CHUNK)]
    for i, chunk in enumerate(chunks):
        send_json(conn, {"t": "xq-voice-part", "id": chat_msg["id"],
                         "seq": i, "total": len(chunks),
                         "fromRole": chat_msg["fromRole"],
                         "name": chat_msg["name"], "ts": chat_msg["ts"],
                         "mime": voice.get("mime", ""),
                         "dur": voice.get("dur", 0), "data": chunk}, prio=2)


def xq_chat_history(room):
    """历史只发最近 30 条，语音数据全部剥离（只留时长/过期标记，
    点开时走 xq-voice-fetch 懒加载）。客人切后台重连时不再被
    几百 KB 语音历史堵住加入和走棋。"""
    chat = room.chat[-30:]
    out = []
    for m in chat:
        m = dict(m)
        if m.get("voice"):
            v = m["voice"]
            m["voice"] = {"data": "", "mime": v.get("mime", ""),
                          "dur": v.get("dur", 0), "expired": True, "fetchable": True}
        out.append(m)
    return out


def prune_xq_rooms():
    now = time.time()
    dead = [c for c, r in XQ_ROOMS.items()
            if r.host_conn is None and r.guest_conn is None
            and now - r.updated > ROOM_TTL]
    for c in dead:
        del XQ_ROOMS[c]


def xq_remove_from_queue(conn):
    XQ_MATCH_QUEUE[:] = [e for e in XQ_MATCH_QUEUE if e["conn"] is not conn]


def xq_leave_room(conn):
    """离开象棋房间：房主离开关房并通知客人，客人离开释放 guest 位。"""
    room = conn.xq_room
    if room is None:
        return
    if conn.xq_role == "host":
        peer = room.guest_conn
        if peer is not None:
            send_json(peer, {"t": "xq-error", "reason": "房主已退出，房间关闭"})
            peer.xq_room = None
            peer.xq_role = None
        XQ_ROOMS.pop(room.code, None)
    else:
        if not room.over and room.turn_started is not None:
            room.settle_clock()
            room.turn_started = None
        room.guest_token = None
        room.guest_name = None
        room.guest_conn = None
        room.pending = None
        room.updated = time.time()
        broadcast_xq(room, delta=room.presence("host"))
    conn.xq_room = None
    conn.xq_role = None


def xq_pair_match(entry_a, entry_b, minutes):
    """entry_a（先到者）为 host、entry_b 为 guest，红黑随机。"""
    host_color = secrets.choice(("r", "b"))
    code = make_code()
    room = XqRoom(code, host_color, entry_a["name"], minutes)
    room.guest_name = entry_b["name"]
    room.guest_token = secrets.token_hex(8)
    room.host_conn = entry_a["conn"]
    room.guest_conn = entry_b["conn"]
    XQ_ROOMS[code] = room
    entry_a["conn"].xq_room, entry_a["conn"].xq_role = room, "host"
    entry_b["conn"].xq_room, entry_b["conn"].xq_role = room, "guest"
    room.start_clock()
    send_json(entry_a["conn"], {"t": "xq-matched", "code": code,
                                "token": room.host_token, "role": "host",
                                "color": room.color_of("host")}, prio=0)
    send_json(entry_b["conn"], {"t": "xq-matched", "code": code,
                                "token": room.guest_token, "role": "guest",
                                "color": room.color_of("guest")}, prio=0)
    broadcast_xq(room)


def xq_scan_match_queue():
    """后台扫描：同 minutes 配对；先到者等待超 10 秒可跨 minutes 配对，
    时长以先到者为准。"""
    now = time.time()
    while len(XQ_MATCH_QUEUE) >= 2:
        pair = None
        for i in range(len(XQ_MATCH_QUEUE)):
            for j in range(i + 1, len(XQ_MATCH_QUEUE)):
                a, b = XQ_MATCH_QUEUE[i], XQ_MATCH_QUEUE[j]
                if a["minutes"] == b["minutes"] or now - a["since"] > 10:
                    pair = (i, j)
                    break
            if pair:
                break
        if not pair:
            return
        i, j = pair
        entry_b = XQ_MATCH_QUEUE.pop(j)
        entry_a = XQ_MATCH_QUEUE.pop(i)
        xq_pair_match(entry_a, entry_b, entry_a["minutes"])


def xq_check_timeouts():
    for room in list(XQ_ROOMS.values()):
        if not room.minutes or room.over or room.guest_token is None \
                or room.turn_started is None:
            continue
        if room.live_clocks()[room.turn] <= 0:
            room.clocks[room.turn] = 0
            room.finish(xq_opponent(room.turn), "超时")
            broadcast_xq(room)


def xq_background():
    while True:
        time.sleep(1)
        with LOCK:
            prune_xq_rooms()
            xq_scan_match_queue()
            xq_check_timeouts()


def handle_xq_msg(conn, msg):
    """象棋消息处理，调用时已持有 LOCK。"""
    t = msg.get("t")
    prune_xq_rooms()
    if t == "xq-create":
        conn.lite = bool(msg.get("lite"))
        xq_remove_from_queue(conn)
        xq_leave_room(conn)
        code = make_code()
        room = XqRoom(code, msg.get("color"),
                      xq_sanitize_name(msg.get("name"), "房主"),
                      xq_sanitize_minutes(msg.get("minutes")))
        XQ_ROOMS[code] = room
        room.host_conn = conn
        conn.xq_room, conn.xq_role = room, "host"
        send_json(conn, {"t": "xq-created", "code": code,
                         "token": room.host_token, "role": "host",
                         "color": room.color_of("host")}, prio=0)
        broadcast_xq(room)
        return
    if t == "xq-join":
        conn.lite = bool(msg.get("lite"))
        code = str(msg.get("code") or "").strip().upper()
        room = XQ_ROOMS.get(code)
        if room is None:
            send_json(conn, {"t": "xq-error",
                             "reason": "找不到这个房间，邀请码可能错了或房间已关闭"})
            return
        token = msg.get("token")
        if token and token == room.host_token:
            role = "host"
        elif token and room.guest_token and token == room.guest_token:
            role = "guest"
        elif room.guest_token is None:
            role = "guest"
        else:
            send_json(conn, {"t": "xq-error", "reason": "这个房间已经有两个人了"})
            return
        xq_remove_from_queue(conn)
        if conn.xq_room is not None and conn.xq_room is not room:
            xq_leave_room(conn)
        if role == "guest" and room.guest_token is None:
            room.guest_token = secrets.token_hex(8)
            room.guest_name = xq_sanitize_name(msg.get("name"), "客人")
        elif msg.get("name"):
            name = xq_sanitize_name(msg.get("name"), room.name_of(role))
            if role == "host":
                room.host_name = name
            else:
                room.guest_name = name
        old = room.host_conn if role == "host" else room.guest_conn
        if old is not None and old is not conn:
            old.xq_room = None
            old.xq_role = None
        if role == "host":
            room.host_conn = conn
        else:
            room.guest_conn = conn
        conn.xq_room, conn.xq_role = room, role
        room.updated = time.time()
        room.start_clock()
        # seq 先自增再发全量+presence，两边同 seq，避免客人首步
        # 因 seq 跳变误判丢包、拉全量同步（跨国往返+整盘重画）
        room.seq += 1
        send_json(conn, {"t": "xq-joined", "code": code,
                         "token": room.host_token if role == "host"
                         else room.guest_token,
                         "role": role, "color": room.color_of(role)}, prio=0)
        send_xq_full(conn, room, role)
        peer = room.guest_conn if role == "host" else room.host_conn
        if peer is not None:
            if getattr(peer, "lite", False):
                pmsg = room.presence("guest" if role == "host" else "host")
                pmsg["seq"] = room.seq
                send_json(peer, pmsg, prio=0)
            else:
                broadcast_xq(room)
        # lite 客户端加入后空闲时自己拉聊天历史，不堵加入路径；
        # 旧客户端保持原行为立即发
        if not getattr(conn, "lite", False):
            send_json(conn, {"t": "xq-chat-history",
                             "chat": xq_chat_history(room)}, prio=2)
        return
    if t == "xq-match":
        conn.lite = bool(msg.get("lite"))
        if conn.xq_room is not None:
            send_json(conn, {"t": "xq-reject", "reason": "已在房间中，先离开再匹配"})
            return
        xq_remove_from_queue(conn)
        entry = {"conn": conn,
                 "name": xq_sanitize_name(msg.get("name"), "玩家"),
                 "minutes": xq_sanitize_minutes(msg.get("minutes")),
                 "since": time.time()}
        now = time.time()
        candidate = None
        for e in XQ_MATCH_QUEUE:
            if e["minutes"] == entry["minutes"]:
                candidate = e
                break
        if candidate is None:
            for e in XQ_MATCH_QUEUE:
                if now - e["since"] > 10:
                    candidate = e
                    break
        if candidate is not None:
            XQ_MATCH_QUEUE.remove(candidate)
            xq_pair_match(candidate, entry, candidate["minutes"])
        else:
            XQ_MATCH_QUEUE.append(entry)
            send_json(conn, {"t": "xq-waiting-match"})
        return
    if t == "xq-match-cancel":
        xq_remove_from_queue(conn)
        return
    if t == "xq-ping":
        send_json(conn, {"t": "xq-pong", "ts": msg.get("ts"),
                         "serverTs": int(time.time() * 1000)}, prio=0)
        return
    room = conn.xq_room
    if room is None:
        send_json(conn, {"t": "xq-error", "reason": "还没加入象棋房间"})
        return
    room.updated = time.time()
    peer = room.guest_conn if conn.xq_role == "host" else room.host_conn
    if t == "xq-move":
        err = room.apply_move(conn.xq_role, msg.get("fx"), msg.get("fy"),
                              msg.get("tx"), msg.get("ty"))
        if err:
            send_json(conn, {"t": "xq-reject", "reason": err}, prio=0)
            if room.over:  # 超时判负需同步终局
                broadcast_xq(room)
        else:
            broadcast_xq(room, delta=room.delta(dict(room.moves[-1])))
    elif t in ("xq-undo-request", "xq-restart-request", "xq-draw-request"):
        if t == "xq-undo-request" and not room.moves:
            send_json(conn, {"t": "xq-reject", "reason": "还没有棋步可悔"})
        elif t == "xq-draw-request" and room.over:
            send_json(conn, {"t": "xq-reject", "reason": "对局已结束"})
        elif peer is None:
            send_json(conn, {"t": "xq-reject", "reason": "好友不在线，等他回来再说"})
        else:
            room.pending = {"kind": t, "from": conn.xq_role}
            send_json(peer, {"t": "xq-req", "kind": t, "from": conn.xq_role})
    elif t in ("xq-undo-agree", "xq-restart-agree", "xq-draw-agree"):
        want = {"xq-undo-agree": "xq-undo-request",
                "xq-restart-agree": "xq-restart-request",
                "xq-draw-agree": "xq-draw-request"}[t]
        pending = room.pending
        if not pending or pending["kind"] != want \
                or pending["from"] == conn.xq_role:
            send_json(conn, {"t": "xq-reject", "reason": "没有待确认的请求"})
            return
        requester = pending["from"]
        room.pending = None
        if t == "xq-undo-agree":
            if room.undo(requester):
                broadcast_xq(room)
            else:
                send_json(conn, {"t": "xq-reject", "reason": "还没有棋步可悔"})
        elif t == "xq-restart-agree":
            room.reset_board()
            room.start_clock()
            broadcast_xq(room)
        else:
            if room.over:
                send_json(conn, {"t": "xq-reject", "reason": "对局已结束"})
            else:
                room.finish("draw", "和棋")
                broadcast_xq(room)
    elif t == "xq-resign":
        if room.over:
            send_json(conn, {"t": "xq-reject", "reason": "对局已结束"})
        elif room.guest_token is None:
            send_json(conn, {"t": "xq-reject", "reason": "好友还没加入"})
        else:
            room.finish(xq_opponent(room.color_of(conn.xq_role)), "认输")
            broadcast_xq(room)
    elif t == "xq-history":
        send_json(conn, {"t": "xq-chat-history",
                         "chat": xq_chat_history(room)}, prio=2)
    elif t == "xq-voice-fetch":
        vid = msg.get("id")
        target = next((m for m in room.chat
                       if m["id"] == vid and m.get("voice")), None)
        if target is not None:
            send_xq_voice(conn, target)
    elif t == "xq-sync":
        send_xq_full(conn, room, conn.xq_role)
    elif t == "xq-leave":
        xq_leave_room(conn)
    elif t == "xq-chat":
        text = msg.get("text")
        if not isinstance(text, str) or not text.strip():
            send_json(conn, {"t": "xq-reject", "reason": "聊天内容为空"})
        elif len(text) > XQ_TEXT_MAX:
            send_json(conn, {"t": "xq-reject", "reason": "聊天内容太长（最多500字）"})
        else:
            chat_msg = room.add_chat(conn.xq_role, text=text)
            for c in (room.host_conn, room.guest_conn):
                if c is not None:
                    send_json(c, {"t": "xq-chat", "msg": chat_msg}, prio=1)
    elif t == "xq-voice":
        data = msg.get("data")
        mime = msg.get("mime")
        dur = msg.get("dur")
        if not isinstance(data, str) or not data:
            send_json(conn, {"t": "xq-reject", "reason": "语音数据为空"})
        elif len(data) > XQ_VOICE_MAX:
            send_json(conn, {"t": "xq-reject", "reason": "语音太大了"})
        elif isinstance(dur, bool) or not isinstance(dur, (int, float)) \
                or not (0 < dur <= XQ_VOICE_DUR_MAX):
            send_json(conn, {"t": "xq-reject", "reason": "语音时长不合法（最多60秒）"})
        elif mime is not None and (not isinstance(mime, str) or len(mime) > 64):
            send_json(conn, {"t": "xq-reject", "reason": "语音格式不合法"})
        else:
            voice = {"data": data, "mime": mime or "", "dur": dur}
            chat_msg = room.add_chat(conn.xq_role, voice=voice)
            for c in (room.host_conn, room.guest_conn):
                if c is not None:
                    send_xq_voice(c, chat_msg)
    elif t == "xq-voice-part":
        # 客户端分片上传，收齐再广播；分片本身不占走棋通道
        vid = msg.get("vid")
        seq, total = msg.get("seq"), msg.get("total")
        data = msg.get("data")
        if not isinstance(vid, str) or not vid or len(vid) > 64 \
                or isinstance(seq, bool) or not isinstance(seq, int) \
                or isinstance(total, bool) or not isinstance(total, int) \
                or not (1 <= total <= 64) or not (0 <= seq < total) \
                or not isinstance(data, str) or len(data) > VOICE_CHUNK + 1024:
            send_json(conn, {"t": "xq-reject", "reason": "语音分片不合法"})
        else:
            buf = conn.voice_buf.setdefault(
                vid, {"parts": {}, "total": total, "ts": time.time()})
            buf["parts"][seq] = data
            if len(buf["parts"]) == total:
                del conn.voice_buf[vid]
                full = "".join(buf["parts"][i] for i in range(total))
                dur = msg.get("dur")
                mime = msg.get("mime")
                if len(full) > XQ_VOICE_MAX:
                    send_json(conn, {"t": "xq-reject", "reason": "语音太大了"})
                elif isinstance(dur, bool) or not isinstance(dur, (int, float)) \
                        or not (0 < dur <= XQ_VOICE_DUR_MAX):
                    send_json(conn, {"t": "xq-reject",
                                     "reason": "语音时长不合法（最多60秒）"})
                else:
                    voice = {"data": full,
                             "mime": mime if isinstance(mime, str)
                             and len(mime) <= 64 else "",
                             "dur": dur}
                    chat_msg = room.add_chat(conn.xq_role, voice=voice)
                    for c in (room.host_conn, room.guest_conn):
                        if c is not None:
                            send_xq_voice(c, chat_msg)
            # 清理过期未收齐的分片缓冲
            now = time.time()
            for k in [k for k, v in conn.voice_buf.items()
                      if now - v["ts"] > 60]:
                del conn.voice_buf[k]
    else:
        send_json(conn, {"t": "xq-reject", "reason": "未知消息"})



# ---------------- 传奇世界联机（cq-） ----------------
CQ_CLASSES = {"warrior", "swordsman", "assassin", "mage", "archer",
              "taoist", "dragon", "paladin"}


def cq_broadcast(code, obj, exclude=None):
    for c in list(CQ_ROOMS.get(code, {}).values()):
        if c is not exclude:
            send_json(c, obj, prio=1)


def cq_leave(conn, notify=True):
    code, cid = conn.cq_code, conn.cq_id
    if not code:
        return
    room = CQ_ROOMS.get(code, {})
    room.pop(cid, None)
    if not room:
        CQ_ROOMS.pop(code, None)
    conn.cq_code = None
    conn.cq_id = None
    if notify:
        cq_broadcast(code, {"t": "cq-leave", "id": cid})


def _cq_num(v, lo, hi, default=0.0):
    if isinstance(v, bool) or not isinstance(v, (int, float)):
        return default
    return max(lo, min(hi, float(v)))


def handle_cq_msg(conn, msg):
    t = msg.get("t")
    if t == "cq-join":
        code = str(msg.get("code") or "BIQI").strip().upper()[:12] or "BIQI"
        name = str(msg.get("name") or "无名侠客").strip()[:16] or "无名侠客"
        cls = msg.get("cls") if msg.get("cls") in CQ_CLASSES else "swordsman"
        cq_leave(conn, notify=False)
        room = CQ_ROOMS.setdefault(code, {})
        if len(room) >= 24:
            send_json(conn, {"t": "cq-error", "reason": "房间人数已满"})
            return
        cid = secrets.token_hex(6)
        conn.cq_code, conn.cq_id = code, cid
        conn.cq_name, conn.cq_cls = name, cls
        conn.cq_pos = (_cq_num(msg.get("x"), -60, 60),
                       _cq_num(msg.get("z"), -60, 60))
        room[cid] = conn
        players = [{"id": c.cq_id, "name": c.cq_name, "cls": c.cq_cls,
                    "female": bool(getattr(c, "cq_female", False)),
                    "x": c.cq_pos[0], "z": c.cq_pos[1]}
                   for c in room.values()]
        conn.cq_female = bool(msg.get("female"))
        send_json(conn, {"t": "cq-joined", "id": cid, "code": code,
                         "players": players})
        cq_broadcast(code, {"t": "cq-player", "player": {
            "id": cid, "name": name, "cls": cls,
            "female": conn.cq_female,
            "x": conn.cq_pos[0], "z": conn.cq_pos[1]}}, exclude=conn)
        return
    if not conn.cq_code:
        send_json(conn, {"t": "cq-error", "reason": "还没加入联机房间"})
        return
    code = conn.cq_code
    room = CQ_ROOMS.get(code, {})
    if t == "cq-pos":
        now = time.time()
        if now - conn.cq_last_pos < 0.08:  # 限速，防刷屏
            return
        conn.cq_last_pos = now
        x = _cq_num(msg.get("x"), -60, 60, conn.cq_pos[0])
        z = _cq_num(msg.get("z"), -60, 60, conn.cq_pos[1])
        # 防瞬移作弊：单次位移上限
        dx, dz = x - conn.cq_pos[0], z - conn.cq_pos[1]
        dist = (dx * dx + dz * dz) ** 0.5
        if dist > 14:
            x = conn.cq_pos[0] + dx / dist * 14
            z = conn.cq_pos[1] + dz / dist * 14
        conn.cq_pos = (x, z)
        cq_broadcast(code, {"t": "cq-pos", "id": conn.cq_id, "x": x, "z": z,
                            "ry": _cq_num(msg.get("ry"), -7, 7),
                            "hp": int(_cq_num(msg.get("hp"), 0, 999999)),
                            "moving": bool(msg.get("moving"))}, exclude=conn)
    elif t == "cq-chat":
        text = str(msg.get("text") or "").strip()[:120]
        if text:
            cq_broadcast(code, {"t": "cq-chat", "name": conn.cq_name,
                                "text": text})
    elif t in ("cq-party", "cq-party-accept"):
        target = room.get(str(msg.get("to") or ""))
        if target is not None and target is not conn:
            send_json(target, {"t": t, "from": conn.cq_id,
                               "name": conn.cq_name})
    elif t == "cq-hit":
        now = time.time()
        if now - conn.cq_last_hit < 0.65:
            return
        target = room.get(str(msg.get("to") or ""))
        if target is None or target is conn:
            return
        dx = target.cq_pos[0] - conn.cq_pos[0]
        dz = target.cq_pos[1] - conn.cq_pos[1]
        if (dx * dx + dz * dz) ** 0.5 > 18:
            send_json(conn, {"t": "cq-error", "reason": "距离太远，打不到对方"})
            return
        conn.cq_last_hit = now
        dmg = int(_cq_num(msg.get("dmg"), 0, 16000))
        send_json(target, {"t": "cq-hit", "name": conn.cq_name, "dmg": dmg})
    elif t == "cq-leave":
        cq_leave(conn)


# ---------------- 房间消息处理 ----------------
class Conn:
    """每连接独立发送队列+写线程。发送只入队（微秒级），
    慢连接写阻塞只堵自己；走棋帧可插队到语音分片之前。"""

    def __init__(self, handler):
        self.rfile = handler.rfile
        self.wfile = handler.wfile
        self.sock = handler.connection
        self.room = None
        self.role = None
        self.xq_room = None
        self.xq_role = None
        self.cq_code = None
        self.cq_id = None
        self.cq_name = None
        self.cq_cls = None
        self.cq_pos = (0.0, 10.0)
        self.cq_last_pos = 0.0
        self.cq_last_hit = 0.0
        self.lite = False
        self.voice_buf = {}
        self._queues = ([], [], [])  # 0走棋 1普通 2语音
        self._cond = threading.Condition()
        self._closed = False
        self._writer = threading.Thread(target=self._write_loop, daemon=True)
        self._writer.start()

    def enqueue(self, frame, prio=1):
        with self._cond:
            if self._closed:
                return
            self._queues[max(0, min(2, prio))].append(frame)
            self._cond.notify()

    def _write_loop(self):
        while True:
            with self._cond:
                while not self._closed and not any(self._queues):
                    self._cond.wait()
                if self._closed and not any(self._queues):
                    return
                for q in self._queues:
                    if q:
                        frame = q.pop(0)
                        break
            try:
                self.wfile.write(frame)
                self.wfile.flush()
            except OSError:
                self.close()
                return

    def close(self):
        with self._cond:
            self._closed = True
            self._cond.notify_all()
        try:
            self.sock.shutdown(socket.SHUT_RDWR)
        except OSError:
            pass


def broadcast(room, delta=None):
    room.seq += 1
    base = None
    for c in (room.host_conn, room.guest_conn):
        if c is None:
            continue
        if delta is not None and getattr(c, "lite", False):
            msg = dict(delta)
            msg["seq"] = room.seq
            send_json(c, msg, prio=0)
        else:
            if base is None:
                base = room.state()
            msg = dict(base)
            msg["seq"] = room.seq
            send_json(c, msg, prio=0)


def detach(conn):
    with LOCK:
        cq_leave(conn)
    """连接断开：标记离线并广播，房间保留供重连。"""
    with LOCK:
        room = conn.room
        if room is not None:
            if room.host_conn is conn:
                room.host_conn = None
            if room.guest_conn is conn:
                room.guest_conn = None
            room.updated = time.time()
            conn.room = None
            broadcast(room, delta=room.presence())
        xq_remove_from_queue(conn)
        xq_room = conn.xq_room
        if xq_room is not None:
            if xq_room.host_conn is conn:
                xq_room.host_conn = None
            if xq_room.guest_conn is conn:
                xq_room.guest_conn = None
            xq_room.updated = time.time()
            conn.xq_room = None
            conn.xq_role = None
            broadcast_xq(xq_room, delta=xq_room.presence(
                "host" if xq_room.host_conn is not None else "guest"))


def handle_msg(conn, msg):
    t = msg.get("t")
    with LOCK:
        if isinstance(t, str) and t.startswith("xq-"):
            handle_xq_msg(conn, msg)
            return
        if isinstance(t, str) and t.startswith("cq-"):
            handle_cq_msg(conn, msg)
            return
        prune_rooms()
        if t == "create":
            conn.lite = bool(msg.get("lite"))
            code = make_code()
            room = Room(code, msg.get("hostColor"))
            ROOMS[code] = room
            room.host_conn = conn
            conn.room, conn.role = room, "host"
            send_json(conn, {"t": "created", "code": code,
                             "token": room.host_token, "role": "host"})
            broadcast(room)
            return
        if t in ("join", "hello"):
            conn.lite = bool(msg.get("lite"))
            code = str(msg.get("code") or "").strip().upper()
            room = ROOMS.get(code)
            if room is None:
                send_json(conn, {"t": "error", "reason": "找不到这个房间，邀请码可能错了或房间已关闭"})
                return
            token = msg.get("token")
            if token and token == room.host_token:
                role = "host"
            elif token and room.guest_token and token == room.guest_token:
                role = "guest"
            elif room.guest_token is None:
                role = "guest"
                room.guest_token = secrets.token_hex(8)
            else:
                send_json(conn, {"t": "error", "reason": "这个房间已经有两个人了"})
                return
            old = room.host_conn if role == "host" else room.guest_conn
            if old is not None and old is not conn:
                old.room = None  # 旧连接被新连接顶替
            if role == "host":
                room.host_conn = conn
            else:
                room.guest_conn = conn
            conn.room, conn.role = room, role
            room.updated = time.time()
            send_json(conn, {"t": "joined", "code": code, "role": role,
                             "token": room.host_token if role == "host" else room.guest_token})
            room.seq += 1
            full = room.state()
            full["seq"] = room.seq
            send_json(conn, full, prio=0)
            peer = room.guest_conn if role == "host" else room.host_conn
            if peer is not None:
                if getattr(peer, "lite", False):
                    pmsg = room.presence()
                    pmsg["seq"] = room.seq
                    send_json(peer, pmsg, prio=0)
                else:
                    broadcast(room)
            return
        if t == "ping-app":
            send_json(conn, {"t": "pong-app", "ts": msg.get("ts"),
                             "serverTs": int(time.time() * 1000)}, prio=0)
            return
        room = conn.room
        if room is None:
            send_json(conn, {"t": "error", "reason": "还没加入房间"})
            return
        room.updated = time.time()
        peer = room.guest_conn if conn.role == "host" else room.host_conn
        if t == "move":
            err = room.apply_move(conn.role, msg.get("x"), msg.get("y"))
            if err:
                send_json(conn, {"t": "reject", "reason": err}, prio=0)
                broadcast(room)
            else:
                broadcast(room, delta=room.delta(dict(room.moves[-1])))
        elif t in ("undo-request", "restart-request"):
            if peer is not None:
                send_json(peer, {"t": "req", "kind": t, "from": conn.role})
            else:
                send_json(conn, {"t": "reject", "reason": "好友不在线，等他回来再说"})
        elif t == "undo-agree":
            if room.undo():
                broadcast(room)
        elif t == "restart-agree":
            room.reset()
            broadcast(room)
        elif t == "resign":
            if not room.over:
                room.over = True
                room.winner = room.color_of("guest" if conn.role == "host" else "host")
                broadcast(room)
        elif t == "leave":
            if conn.role == "host":
                # 房主退出关闭房间，通知客人
                if peer is not None:
                    send_json(peer, {"t": "error", "reason": "房主已退出，房间关闭"})
                    peer.room = None
                ROOMS.pop(room.code, None)
            else:
                room.guest_token = None
                room.guest_conn = None
                broadcast(room, delta=room.presence())
            conn.room = None
        elif t == "sync":
            room.seq += 1
            full = room.state()
            full["seq"] = room.seq
            send_json(conn, full, prio=0)
        elif t == "ping-app":
            send_json(conn, {"t": "pong-app", "ts": msg.get("ts"),
                             "serverTs": int(time.time() * 1000)}, prio=0)


# ---------------- HTTP + WS 服务 ----------------
class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt, *args):
        pass

    def do_GET(self):
        path = urlparse(self.path).path
        if path == "/ws":
            self.handle_ws()
            return
        self.serve_static(path)

    def serve_static(self, path):
        rel = unquote(path).lstrip("/")
        if rel == "" or rel.endswith("/"):
            rel += "index.html"
        full = os.path.normpath(os.path.join(ROOT, rel))
        if not full.startswith(ROOT) or not os.path.isfile(full):
            body = b"404 Not Found"
            self.send_response(404)
            self.send_header("Content-Type", "text/plain; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return
        with open(full, "rb") as f:
            body = f.read()
        ctype = mimetypes.guess_type(full)[0] or "application/octet-stream"
        if ctype.startswith("text/") or ctype in ("application/javascript", "application/json"):
            ctype += "; charset=utf-8"
        self.send_response(200)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-cache")
        self.end_headers()
        self.wfile.write(body)

    def handle_ws(self):
        key = self.headers.get("Sec-WebSocket-Key")
        if not key or "websocket" not in (self.headers.get("Upgrade") or "").lower():
            self.send_response(400)
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        self.send_response(101, "Switching Protocols")
        self.send_header("Upgrade", "websocket")
        self.send_header("Connection", "Upgrade")
        self.send_header("Sec-WebSocket-Accept", ws_accept_key(key))
        self.end_headers()
        self.close_connection = True
        try:
            # 关 Nagle：小走棋帧立即发，不等攒包（跨国链路每帧省几十 ms）
            self.connection.setsockopt(socket.IPPROTO_TCP,
                                       socket.TCP_NODELAY, 1)
            self.connection.setsockopt(socket.SOL_SOCKET,
                                       socket.SO_KEEPALIVE, 1)
        except OSError:
            pass
        conn = Conn(self)
        try:
            while True:
                op, payload = read_frame(self.rfile)
                if op == 0x8:  # close
                    try:
                        send_frame(conn, payload[:2], opcode=0x8)
                    except OSError:
                        pass
                    break
                if op == 0x9:  # ping -> pong
                    send_frame(conn, payload, opcode=0xA)
                    continue
                if op == 0xA:
                    continue
                if op not in (0x1, 0x2):
                    continue
                try:
                    msg = json.loads(payload.decode("utf-8"))
                except (ValueError, UnicodeDecodeError):
                    continue
                if isinstance(msg, dict):
                    handle_msg(conn, msg)
        except (ConnectionError, OSError):
            pass
        finally:
            detach(conn)
            conn.close()


if __name__ == "__main__":
    server = ThreadingHTTPServer(("0.0.0.0", PORT), Handler)
    server.daemon_threads = True
    threading.Thread(target=xq_background, daemon=True).start()
    print(f"yang-space server on :{PORT}, root={ROOT}", flush=True)
    server.serve_forever()
