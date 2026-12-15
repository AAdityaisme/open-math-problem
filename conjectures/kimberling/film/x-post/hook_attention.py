"""10 s silent attention hook, two variants: A "wall of red" cards, B kinetic type with dominoes.

Counts, card order and the tile strips on each card come from build.py (rows parsed from the paper,
checked against brute force by build.check()). 2019 is the OEIS creation year of Kimberling's
A325xxx entries cited in the paper (A325417: created 2019-04-24).
"""
from functools import lru_cache
from math import cos, exp, pi, radians, sin

from PIL import Image, ImageDraw

import build as b

W, H, FPS, N_FRAMES = 1080, 1350, 30, 300
YEAR = 2019
N_ALL, N_EASY, N_HARD = len(b.rows), len(b.easy), len(b.hard)
assert (N_ALL, N_EASY, N_HARD) == (21, 11, 10)

BG, WHITE, RED, GREEN, YELLOW = "#0A0C11", "#FFFFFF", "#FF3B30", "#14C870", "#FFD400"
DARK_RED, INK = "#B0170E", "#141821"

easy_idx = [i for i, r in enumerate(b.rows) if r.simple]
hard_idx = [i for i, r in enumerate(b.rows) if not r.simple]


def clamp(x):
    return max(0.0, min(1.0, x))


def out_back(t, s=2.2):
    t = clamp(t) - 1
    return 1 + t * t * ((s + 1) * t + s)


def in_out(t):
    t = clamp(t)
    return t * t * (3 - 2 * t)


def phase(f, start, frames):
    return (f - start) / frames


def shake(f, hits, amp):
    dx = dy = 0.0
    for h in hits:
        if f >= h:
            k = amp * exp(-(f - h) / 3.5)
            dx += k * sin(f * 2.3 + h * 1.7)
            dy += k * cos(f * 3.1 + h * 0.9)
    return dx, dy


@lru_cache(256)
def text(words, size, color, weight=0):
    face = b.font(size, weight)
    x0, y0, x1, y1 = face.getbbox(words)
    img = Image.new("RGBA", (x1 - x0 + 8, y1 - y0 + 8), (0, 0, 0, 0))
    ImageDraw.Draw(img).text((4 - x0, 4 - y0), words, fill=color, font=face)
    return img


def fit(words, size, color, width=1000, weight=0):
    img = text(words, size, color, weight)
    if img.width > width:
        img = text(words, int(size * width / img.width), color, weight)
    return img


def put(canvas, img, cx, cy, scale=1.0, angle=0.0, alpha=1.0):
    if alpha <= 0 or scale <= 0.01:
        return
    if scale != 1:
        img = img.resize((max(1, round(img.width * scale)), max(1, round(img.height * scale))), Image.BICUBIC)
    if angle:
        img = img.rotate(angle, Image.BICUBIC, expand=True)
    if alpha < 1:
        img = img.copy()
        img.putalpha(img.getchannel("A").point(lambda v: round(v * alpha)))
    x, y = round(cx - img.width / 2), round(cy - img.height / 2)
    canvas.alpha_composite(img, (max(x, 0), max(y, 0)), (max(-x, 0), max(-y, 0)))


def slab(canvas, cy, h, color=BG, alpha=235):
    over = Image.new("RGBA", canvas.size, (0, 0, 0, 0))
    r, g, bl = Image.new("RGB", (1, 1), color).getpixel((0, 0))
    ImageDraw.Draw(over).rectangle((0, cy - h // 2, W, cy + h // 2), fill=(r, g, bl, alpha))
    canvas.alpha_composite(over)


def check_mark(d, cx, cy, s, color, width):
    d.line([(cx - s, cy), (cx - s * 0.3, cy + s * 0.7), (cx + s, cy - s * 0.8)], fill=color, width=width, joint="curve")


@lru_cache(None)
def card(i, solved, w=330, h=172):
    img = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    d.rounded_rectangle((0, 0, w - 1, h - 1), 22, fill=GREEN if solved else RED)
    tiles = b.rows[i].tiles[1:13]
    step = (w - 40) / len(tiles)
    for k, on in enumerate(tiles):
        x = 20 + k * step
        box = (x, 18, x + step - 5, 18 + step - 5)
        d.rectangle(box, fill=WHITE) if on else d.rectangle(box, outline=(255, 255, 255, 150), width=3)
    if solved:
        check_mark(d, w / 2, h * 0.64, 34, WHITE, 15)
    else:
        q = text("?", 92, WHITE)
        img.alpha_composite(q, (round(w / 2 - q.width / 2), round(h * 0.64 - q.height / 2)))
    return img


def card_center(i):
    col, row = i % 3, i // 3
    return 30 + 165 + col * 345, 28 + 86 + row * 187


def flip(canvas, i, p, x, y, scale=1.0):
    """Card flip red→green as p goes 0→1: squash to an edge, swap face, spring back."""
    face = card(i, p >= 0.5)
    sx = abs(cos(pi * clamp(p))) if 0 < p < 1 else 1.0
    lift = 1 + 0.18 * sin(pi * clamp(p))
    w, h = round(face.width * scale * lift * max(sx, 0.02)), round(face.height * scale * lift)
    put(canvas, face.resize((w, h), Image.BICUBIC), x, y)


def camera(canvas, zoom, dx, dy):
    if zoom == 1 and dx == 0 and dy == 0:
        return canvas
    zoom = max(zoom, W / (W - 2 * abs(dx)), H / (H - 2 * abs(dy)))
    cw, ch = W / zoom, H / zoom
    x0, y0 = min(max(0, (W - cw) / 2 - dx), W - cw), min(max(0, (H - ch) / 2 - dy), H - ch)
    return canvas.resize((W, H), Image.BICUBIC, box=(x0, y0, x0 + cw, y0 + ch))


def end_card(canvas, f, start):
    t = f - start
    slab(canvas, 640, 860, alpha=min(235, 60 + t * 25))
    put(canvas, fit(f"{N_ALL}/{N_ALL}", 330, GREEN), W / 2, 420, out_back(phase(f, start, 7)) * (1 + 0.6 * (1 - clamp(phase(f, start, 3)))))
    put(canvas, fit("SOLVED", 190, WHITE), W / 2, 680, out_back(phase(f, start + 4, 7)))
    put(canvas, fit("Checked in Lean.", 92, WHITE, 900, 800), W / 2 + 140 * (1 - out_back(phase(f, start + 12, 8))), 860, alpha=clamp(phase(f, start + 12, 4)))
    put(canvas, fit(b.author, 84, YELLOW, 900, 800), W / 2 - 140 * (1 - out_back(phase(f, start + 19, 8))), 985, alpha=clamp(phase(f, start + 19, 4)))


# Variant A: wall of red cards.
LAND = sorted(range(N_ALL), key=lambda i: (i * 7) % N_ALL)
A_RULE, A_FLIP, A_HOLD, A_STAMP, A_END = 66, 84, 135, 176, 245
flip_at = {i: A_FLIP + 2 * k for k, i in enumerate(easy_idx)}
stamp_at = {i: A_STAMP + 6.5 * k for k, i in enumerate(hard_idx)}


def frame_a(f):
    c = Image.new("RGBA", (W, H), BG)
    hits = [-20 + 0.9 * k + 7 for k in range(N_ALL)] + [36, A_RULE + 4, A_FLIP, A_HOLD] + list(stamp_at.values()) + [A_END]
    for k, i in enumerate(LAND):
        x, y = card_center(i)
        if f < A_HOLD or f >= A_END:
            land = -20 + 0.9 * k
            p = phase(f, land, 7)
            s = 1 + 0.9 * (1 - out_back(p)) if p < 1 else 1.0
            if 36 <= f < A_RULE:
                s *= 1 + 0.035 * sin((f - 36) * 0.9 + i)
            if f >= A_END:
                put(c, card(i, True), x, y)
            elif i in flip_at and f >= A_FLIP:
                flip(c, i, phase(f, flip_at[i], 6), x, y)
            elif p > 0:
                put(c, card(i, False), x, y, s, alpha=clamp(p * 2))
        elif i in flip_at:
            put(c, card(i, True), x, y, alpha=0.28)
        else:
            st = stamp_at[i]
            if f < st:
                jx, jy = (6 * sin(f * 3.7 + i), 4 * cos(f * 4.3 + i)) if f < A_STAMP else (0, 0)
                put(c, card(i, False), x + jx, y + jy, angle=3 * sin(f * 2.9 + i) if f < A_STAMP else 0)
            else:
                flip(c, i, phase(f, st, 5), x, y)
                p = phase(f, st - 3, 4)
                if p < 2.5:
                    stamp = Image.new("RGBA", (150, 150), (0, 0, 0, 0))
                    sd = ImageDraw.Draw(stamp)
                    sd.ellipse((4, 4, 146, 146), fill=WHITE)
                    check_mark(sd, 75, 78, 36, GREEN, 17)
                    put(c, stamp, x, y, 1 + 1.6 * (1 - out_back(p)), alpha=clamp(2.5 - p))
    if f < 36:
        slab(c, 660, 470)
        put(c, fit("UNSOLVED", 230, WHITE), W / 2, 590, 1 + 0.35 * (1 - out_back(phase(f, -3, 8))))
        put(c, fit(f"SINCE {YEAR}.", 130, YELLOW), W / 2, 790 + 60 * (1 - out_back(phase(f, 4, 8))))
    elif f < A_RULE:
        slab(c, 660, 560)
        put(c, fit(str(N_ALL), 380, RED), W / 2, 560, out_back(phase(f, 36, 6)) * (1 + 0.4 * (1 - clamp(phase(f, 36, 3)))))
        put(c, fit("CONJECTURES.", 130, WHITE), W / 2, 830, alpha=clamp(phase(f, 40, 3)), scale=out_back(phase(f, 40, 7)))
    elif f < A_FLIP:
        lead = -300 + 1700 * in_out(phase(f, A_RULE, 8))
        band = Image.new("RGBA", (W + 600, 300), (0, 0, 0, 0))
        ImageDraw.Draw(band).rectangle((0, 0, min(W + 600, lead + 300), 300), fill=YELLOW)
        words = text("ONE RULE.", 210, INK)
        band.alpha_composite(words, (300 + (W - words.width) // 2, (300 - words.height) // 2))
        if lead < W + 300:
            ImageDraw.Draw(band).rectangle((max(0, lead + 300), 0, W + 600, 300), fill=(0, 0, 0, 0))
        put(c, band, W / 2, 660, angle=8)
    elif f < A_HOLD:
        done = sum(f >= t + 3 for t in flip_at.values())
        slab(c, 660, 470, alpha=215)
        bump = 1 + 0.25 * max(0.0, 1 - (f - max([A_FLIP] + [t + 3 for t in flip_at.values() if f >= t + 3])) / 4)
        put(c, fit(str(done), 300, GREEN), W / 2, 590, bump)
        put(c, fit("AT ONCE.", 130, WHITE), W / 2, 800, out_back(phase(f, A_FLIP + 4, 7)))
    elif f < A_STAMP:
        slab(c, 660, 470)
        put(c, fit(str(N_HARD), 300, RED), W / 2, 590, out_back(phase(f, A_HOLD, 6)))
        put(c, fit("HELD OUT.", 140, WHITE), W / 2, 800, out_back(phase(f, A_HOLD + 3, 7)))
    elif f < A_END:
        done = N_EASY + sum(f >= t for t in stamp_at.values())
        slab(c, 660, 470, alpha=215)
        last = max([A_STAMP] + [t for t in stamp_at.values() if f >= t])
        put(c, fit(str(done), 300, GREEN), W / 2, 590, 1 + 0.25 * max(0.0, 1 - (f - last) / 4))
        put(c, fit("ONE BY ONE.", 130, WHITE), W / 2, 800, out_back(phase(f, A_STAMP, 7)))
    else:
        end_card(c, f, A_END)
    if A_FLIP <= f < A_HOLD:
        zoom = 1 + 0.12 * out_back(phase(f, A_FLIP, 6)) - 0.04 * in_out(phase(f, A_FLIP + 8, 30))
    elif A_HOLD <= f < A_HOLD + 6:
        zoom = 1.08 - 0.08 * in_out(phase(f, A_HOLD, 6))
    elif f >= A_END:
        zoom = 1 + 0.05 * in_out(phase(f, A_END, 55))
    else:
        zoom = 1.0
    dx, dy = shake(f, hits, 7)
    if A_FLIP <= f < A_FLIP + 12:
        ex, ey = shake(f, [A_FLIP], 18)
        dx, dy = dx + ex, dy + ey
    return camera(c, zoom, dx, dy)


# Variant B: kinetic type with dominoes.
B_CARDS, B_RULE, B_TOPPLE, B_HOLD, B_KNOCK, B_END = 30, 60, 81, 138, 170, 245
DOM_W, DOM_H, BASE = 58, 300, 1150


def domino(d, x, angle, color, w=DOM_W, h=DOM_H, base=BASE):
    a = radians(angle)
    pts = [(0, 0), (-w, 0), (-w, -h), (0, -h)]
    d.polygon([(x + px * cos(a) - py * sin(a), base + px * sin(a) + py * cos(a)) for px, py in pts], fill=color)


def topple(p):
    return 82 * clamp(p) ** 2


def frame_b(f):
    hits = [0, B_CARDS, B_RULE, B_TOPPLE + 3, B_HOLD, B_END]
    zoom, extra = 1.0, 0.0
    if f < B_CARDS:
        c = Image.new("RGBA", (W, H), RED)
        year = YEAR + min(2026 - YEAR, max(0, (f - 6) // 3))
        put(c, fit(str(year), 380, DARK_RED), W / 2, 1150, 1 + 0.05 * sin(f * 0.6))
        put(c, fit("UNSOLVED", 240, WHITE), W / 2, 560, 1 + 0.9 * (1 - out_back(phase(f, -3, 8))))
        put(c, fit(f"SINCE {YEAR}.", 140, INK), W / 2, 820 + 80 * (1 - out_back(phase(f, 3, 8))))
    elif f < B_RULE:
        c = Image.new("RGBA", (W, H), BG)
        for k in range(N_ALL):
            p = out_back(phase(f, B_CARDS + k * 0.6, 9), 1.4)
            tx, ty = card_center(k)
            sx, sy = W / 2 + (tx - W / 2) * p, H + 200 + (ty - H - 200) * p
            put(c, card(k, False), sx, sy, 0.9, angle=(1 - clamp(p)) * (k * 37 % 60 - 30))
        slab(c, 660, 560, alpha=225)
        put(c, fit(str(N_ALL), 380, RED), W / 2, 560, out_back(phase(f, B_CARDS, 6)) * (1 + 0.4 * (1 - clamp(phase(f, B_CARDS, 3)))))
        put(c, fit("CONJECTURES.", 130, WHITE), W / 2, 830, out_back(phase(f, B_CARDS + 4, 7)))
    elif f < B_TOPPLE:
        c = Image.new("RGBA", (W, H), YELLOW)
        d = ImageDraw.Draw(c)
        bar = -W + 2 * W * in_out(phase(f, B_RULE, 7))
        d.rectangle((bar, 1040, bar + W, 1110), fill=INK)
        put(c, fit("ONE", 330, INK), W / 2 - 220 * (1 - out_back(phase(f, B_RULE, 6))), 450)
        put(c, fit("RULE.", 330, INK), W / 2 + 220 * (1 - out_back(phase(f, B_RULE + 3, 6))), 800)
    elif f < B_HOLD:
        c = Image.new("RGBA", (W, H), BG)
        d = ImageDraw.Draw(c)
        gap = (W - 120) / N_EASY
        xs = [60 + DOM_W + gap * k + (gap - DOM_W) / 2 for k in range(N_EASY)]
        hammer = -200 + (xs[0] - DOM_W - 20 + 200) * clamp(phase(f, B_TOPPLE - 4, 7)) ** 2
        d.rectangle((hammer - 160, BASE - DOM_H + 40, hammer, BASE - DOM_H + 120), fill=YELLOW)
        starts = [B_TOPPLE + 3 + 2.2 * k for k in range(N_EASY)]
        for k in reversed(range(N_EASY)):
            p = phase(f, starts[k], 6)
            domino(d, xs[k], topple(p) + (8 if k == N_EASY - 1 and p >= 1 else 0), GREEN if p > 0.45 else RED)
        done = sum(f >= s + 3 for s in starts)
        last = max([B_TOPPLE] + [s + 3 for s in starts if f >= s + 3])
        put(c, fit(str(done), 330, GREEN), W / 2, 330, 1 + 0.25 * max(0.0, 1 - (f - last) / 4))
        put(c, fit("FALL AT ONCE.", 130, WHITE), W / 2, 580, out_back(phase(f, B_TOPPLE + 6, 7)))
        end_hit = starts[-1] + 6
        zoom = 1 + 0.12 * out_back(phase(f, end_hit, 6)) * (f < B_HOLD)
        hits.append(end_hit)
        extra = 1.0 if end_hit <= f < end_hit + 12 else 0.0
    elif f < B_KNOCK:
        c = Image.new("RGBA", (W, H), RED)
        d = ImageDraw.Draw(c)
        gap = (W - 120) / N_HARD
        for k in range(N_HARD):
            x = 60 + DOM_W + gap * k + (gap - DOM_W) / 2 + 5 * sin(f * 3.3 + k)
            domino(d, x, 3 * sin(f * 2.7 + k * 1.3), INK)
        put(c, fit(str(N_HARD), 330, WHITE), W / 2, 330, out_back(phase(f, B_HOLD, 6)))
        put(c, fit("HELD OUT.", 150, INK), W / 2, 590, out_back(phase(f, B_HOLD + 3, 7)))
    elif f < B_END:
        c = Image.new("RGBA", (W, H), BG)
        d = ImageDraw.Draw(c)
        gap = (W - 120) / N_HARD
        knocks = [B_KNOCK + 6 + 6.5 * k for k in range(N_HARD)]
        hits += knocks
        for k in range(N_HARD):
            x = 60 + DOM_W + gap * k + (gap - DOM_W) / 2
            p = clamp(phase(f, knocks[k], 4))
            h = DOM_H * (1 - 0.85 * p ** 2)
            d.rectangle((x - DOM_W, BASE - h, x, BASE), fill=GREEN if p > 0.3 else RED)
            sp = phase(f, knocks[k] - 3, 4)
            if 0 < sp < 2.5:
                stamp = Image.new("RGBA", (110, 110), (0, 0, 0, 0))
                sd = ImageDraw.Draw(stamp)
                sd.ellipse((3, 3, 107, 107), fill=WHITE)
                check_mark(sd, 55, 57, 26, GREEN, 13)
                put(c, stamp, x - DOM_W / 2, BASE - DOM_H - 70, 1 + 1.4 * (1 - out_back(sp)), alpha=clamp(2.5 - sp))
        done = N_EASY + sum(f >= k for k in knocks)
        last = max([B_KNOCK] + [k for k in knocks if f >= k])
        put(c, fit(str(done), 330, GREEN), W / 2, 330, 1 + 0.25 * max(0.0, 1 - (f - last) / 4))
        put(c, fit("ONE BY ONE.", 130, WHITE), W / 2, 580, out_back(phase(f, B_KNOCK, 7)))
    else:
        c = Image.new("RGBA", (W, H), BG)
        d = ImageDraw.Draw(c)
        gap = (W - 120) / N_ALL
        for k in range(N_ALL):
            x = 60 + gap * (k + 1) - 6
            rise = out_back(phase(f, B_END + k * 0.8, 8), 1.6)
            d.rectangle((x - gap + 12, BASE + 60 - 120 * rise, x, BASE + 60), fill=GREEN)
        end_card(c, f, B_END)
        zoom = 1 + 0.04 * in_out(phase(f, B_END, 55))
    dx, dy = shake(f, hits, 9)
    if extra:
        ex, ey = shake(f, [hits[-1]], 20)
        dx, dy = dx + ex, dy + ey
    return camera(c, zoom, dx, dy)


def render(frame, path):
    writer = b.ff.write_frames(
        str(path), (W, H), fps=FPS, codec="libx264", pix_fmt_out="yuv420p", macro_block_size=1,
        output_params=["-crf", "17", "-preset", "slow", "-movflags", "+faststart", "-an"],
    )
    writer.send(None)
    for f in range(N_FRAMES):
        writer.send(frame(f).convert("RGB").tobytes())
    writer.close()


def contact_sheet(video, path, cols=8, tw=270, th=338):
    frames = b.ff.read_frames(str(video), output_params=["-vf", f"fps=4,scale={tw}:{th}"])
    meta = next(frames)
    thumbs = [Image.frombytes("RGB", (tw, th), data) for data in frames]
    rows_n = -(-len(thumbs) // cols)
    sheet = Image.new("RGB", (cols * (tw + 8) + 8, rows_n * (th + 44) + 8), INK)
    d = ImageDraw.Draw(sheet)
    for k, im in enumerate(thumbs):
        x, y = 8 + k % cols * (tw + 8), 8 + k // cols * (th + 44)
        sheet.paste(im, (x, y))
        b.label(d, x + tw / 2, y + th + 18, f"{k / 4:.2f}s", 24, WHITE, 700)
    sheet.save(path)
    return meta, len(thumbs)


if __name__ == "__main__":
    b.check()
    pick, alt = frame_a, frame_b
    for frame, name, sheet in [(pick, "hook-10s.mp4", "contact-sheet-10s.png"), (alt, "hook-10s-alt.mp4", "contact-sheet-10s-alt.png")]:
        render(frame, b.out / name)
        meta, n = contact_sheet(b.out / name, b.out / sheet)
        print(name, meta["size"], meta["fps"], meta["duration"], f"{(b.out / name).stat().st_size / 1e6:.2f} MB", n, "thumbs")
