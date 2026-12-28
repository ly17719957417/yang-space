#!/usr/bin/env python3
"""洋的空间服务器：静态文件 + 《弈境·五子棋》WebSocket 联机后端。

纯 Python 标准库。HTTP 静态服务目录为脚本所在目录；
WebSocket 路径 /ws，房间管理与落子校验都在服务器端（权威校验：
轮次、禁覆盖、坐标合法、五连判定），全量状态广播给双方。
客人/房主凭 token 同码重连恢复对局。在线状态随状态广播。
端口读环境变量 PORT，默认 27150。
"""
import base64
import hashlib
import json
import mimetypes
import os
import secrets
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
MAX_FRAME = 64 * 1024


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
            "ts": int(time.time() * 1000),
        }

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
LOCK = threading.Lock()


def make_code():
    while True:
        code = "".join(secrets.choice(CODE_CHARS) for _ in range(6))
        if code not in ROOMS:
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


def send_frame(conn, payload, opcode=0x1):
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
    with conn.send_lock:
        conn.wfile.write(bytes(header) + payload)
        conn.wfile.flush()


def send_json(conn, obj):
    try:
        send_frame(conn, json.dumps(obj, ensure_ascii=False))
    except OSError:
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
            data = bytes(d ^ mask[i % 4] for i, d in enumerate(data))
        if op in (0x8, 0x9, 0xA):  # close/ping/pong 控制帧不分片
            return op, data
        if opcode is None:
            opcode = op
        payload += data
        if len(payload) > MAX_FRAME:
            raise ConnectionError("message too large")
        if fin:
            return opcode, payload


# ---------------- 房间消息处理 ----------------
class Conn:
    def __init__(self, handler):
        self.rfile = handler.rfile
        self.wfile = handler.wfile
        self.send_lock = threading.Lock()
        self.room = None
        self.role = None


def broadcast(room):
    msg = room.state()
    for c in (room.host_conn, room.guest_conn):
        if c is not None:
            send_json(c, msg)


def detach(conn):
    """连接断开：标记离线并广播，房间保留供重连。"""
    with LOCK:
        room = conn.room
        if room is None:
            return
        if room.host_conn is conn:
            room.host_conn = None
        if room.guest_conn is conn:
            room.guest_conn = None
        room.updated = time.time()
        conn.room = None
        broadcast(room)


def handle_msg(conn, msg):
    t = msg.get("t")
    with LOCK:
        prune_rooms()
        if t == "create":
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
            broadcast(room)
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
                send_json(conn, {"t": "reject", "reason": err})
            broadcast(room)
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
                broadcast(room)
            conn.room = None
        elif t == "ping-app":
            send_json(conn, {"t": "pong-app"})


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


if __name__ == "__main__":
    server = ThreadingHTTPServer(("0.0.0.0", PORT), Handler)
    server.daemon_threads = True
    print(f"yang-space server on :{PORT}, root={ROOT}", flush=True)
    server.serve_forever()
