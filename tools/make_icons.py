#!/usr/bin/env python3
"""星渊大陆 PWA 图标生成脚本（Pillow 绘制）。
本地与 GitHub Actions 共用：输出 icons/icon-512.png、icon-192.png、apple-touch-icon.png。
之所以走 Actions：Muse 的 GitHub 推送通道只支持 UTF-8 文本，二进制 PNG 由 CI 生成提交。
"""
from PIL import Image, ImageDraw, ImageFilter, ImageFont
import math, os
OUT=os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),'icons')
os.makedirs(OUT,exist_ok=True)
S=1024
img=Image.new('RGB',(S,S),(6,20,28))
d=ImageDraw.Draw(img,'RGBA')
# sky gradient
for y in range(S):
    t=y/S
    r=int(8+30*(1-t)); g=int(28+70*(1-t)**1.5); b=int(52+80*(1-t))
    d.line([(0,y),(S,y)],fill=(r,g,b))
# stars
import random
random.seed(7)
for _ in range(140):
    x,y=random.uniform(0,S),random.uniform(0,S*0.62); rad=random.uniform(1.5,4)
    a=int(random.uniform(90,255))
    d.ellipse([x-rad,y-rad,x+rad,y+rad],fill=(255,255,240,a))
# moon glow
glow=Image.new('RGBA',(S,S),(0,0,0,0)); gd=ImageDraw.Draw(glow)
gd.ellipse([S*0.62,S*0.04,S*1.02,S*0.44],fill=(255,190,90,90))
img=Image.alpha_composite(img.convert('RGBA'),glow.filter(ImageFilter.GaussianBlur(60)))
d=ImageDraw.Draw(img,'RGBA')
d.ellipse([S*0.735,S*0.085,S*0.905,S*0.255],fill=(255,224,160,255))
d.ellipse([S*0.705,S*0.065,S*0.865,S*0.225],fill=(16,52,74,255))
# far mountains
d.polygon([(0,S*0.72),(S*0.20,S*0.42),(S*0.38,S*0.66),(S*0.55,S*0.38),(S*0.74,S*0.64),(S*0.88,S*0.46),(S,S*0.70),(S,S),(0,S)],fill=(14,58,72,255))
# snow caps
for cx,cy,w in [(0.20,0.42,0.07),(0.55,0.38,0.08),(0.88,0.46,0.06)]:
    d.polygon([(S*(cx-w),S*(cy+0.09)),(S*cx,S*cy),(S*(cx+w),S*(cy+0.09)),(S*(cx+w*0.4),S*(cy+0.065)),(S*cx,S*(cy+0.10)),(S*(cx-w*0.4),S*(cy+0.065))],fill=(235,248,255,235))
# near hills
d.polygon([(0,S*0.86),(S*0.26,S*0.66),(S*0.52,S*0.84),(S*0.78,S*0.68),(S,S*0.84),(S,S),(0,S)],fill=(8,40,44,255))
# pine silhouettes
def pine(x,base,h,col=(5,30,34,255)):
    w=h*0.34
    d.rectangle([x-h*0.03,base-h*0.16,x+h*0.03,base],fill=col)
    for i in range(3):
        yy=base-h*0.12-i*h*0.26; ww=w*(1-i*0.24)
        d.polygon([(x-ww/2,yy),(x+ww/2,yy),(x,yy-h*0.42)],fill=col)
for x,b,h in [(0.10,0.98,0.30),(0.20,1.0,0.22),(0.84,0.99,0.28),(0.93,1.0,0.20),(0.70,1.0,0.16)]:
    pine(S*x,S*b,S*h)
# crystal glow
glow=Image.new('RGBA',(S,S),(0,0,0,0)); gd=ImageDraw.Draw(glow)
gd.ellipse([S*0.28,S*0.16,S*0.72,S*0.72],fill=(77,232,216,120))
img=Image.alpha_composite(img,glow.filter(ImageFilter.GaussianBlur(70)))
d=ImageDraw.Draw(img,'RGBA')
# crystal (faceted diamond)
cx,top,bot,mid=S*0.5,S*0.17,S*0.74,S*0.40
left,right=S*0.345,S*0.655
d.polygon([(cx,top),(right,mid),(cx,bot)],fill=(45,200,205,255))
d.polygon([(cx,top),(left,mid),(cx,bot)],fill=(120,245,235,255))
d.polygon([(cx,top),(right,mid),(cx,mid)],fill=(190,255,250,255))
d.polygon([(cx,top),(left,mid),(cx,mid)],fill=(230,255,252,255))
d.line([(cx,top),(cx,bot)],fill=(255,255,255,200),width=5)
d.line([(left,mid),(right,mid)],fill=(255,255,255,160),width=5)
# orbit ring
ring=Image.new('RGBA',(S,S),(0,0,0,0)); rd=ImageDraw.Draw(ring)
rd.ellipse([S*0.20,S*0.40,S*0.80,S*0.58],outline=(255,184,77,230),width=13)
ring=ring.rotate(14,resample=Image.BICUBIC,center=(S/2,S/2))
img=Image.alpha_composite(img,ring); d=ImageDraw.Draw(img,'RGBA')
# sparkles
def spark(x,y,r):
    d.polygon([(x,y-r),(x+r*0.22,y-r*0.22),(x+r,y),(x+r*0.22,y+r*0.22),(x,y+r),(x-r*0.22,y+r*0.22),(x-r,y),(x-r*0.22,y-r*0.22)],fill=(255,240,190,255))
spark(S*0.26,S*0.30,S*0.035); spark(S*0.72,S*0.62,S*0.028); spark(S*0.66,S*0.20,S*0.022)
# ground light pool
pool=Image.new('RGBA',(S,S),(0,0,0,0)); pd=ImageDraw.Draw(pool)
pd.ellipse([S*0.36,S*0.805,S*0.64,S*0.875],fill=(77,232,216,95))
img=Image.alpha_composite(img,pool.filter(ImageFilter.GaussianBlur(16)))
img=img.convert('RGB')
for name,size in [('icon-512.png',512),('icon-192.png',192),('apple-touch-icon.png',180)]:
    img.resize((size,size),Image.LANCZOS).save(os.path.join(OUT,name),optimize=True)
    print(name,size,os.path.getsize(os.path.join(OUT,name)))
