"""Renders erdos881.mp4: explainer film for Erdős #881 at orders 5 and up.

Usage:
    python film.py              -> writes erdos881.mp4 (video stream, silent)
    python film.py --stills DIR -> writes one PNG every 3 s into DIR + contact-sheet.png
"""
import math
import os
import sys

import numpy as np
from fontTools.ttLib import TTFont
from PIL import Image, ImageDraw, ImageFont

HERE = os.path.dirname(os.path.abspath(__file__))
W, H, FPS = 1920, 1080, 30

# Editorial light-paper palette: one cobalt accent + neutrals; green/red only for yes/no.
BG = (245, 242, 235)
SURFACE = (253, 251, 247)
RULE = (216, 210, 198)
GRID = (234, 229, 220)
INK = (20, 22, 28)
MUTED = (104, 108, 118)
FAINT = (168, 165, 156)
ACCENT = (26, 82, 214)
ACCENT_SOFT = (224, 233, 252)
YES_GREEN = (16, 135, 76)
YES_SOFT = (218, 242, 228)
NO_RED = (196, 42, 46)
NO_SOFT = (248, 224, 224)

FONT_FILES = {
    'g': 'SpaceGrotesk-Medium.ttf',
    'gb': 'SpaceGrotesk-Bold.ttf',
    'm': 'JetBrainsMono-Regular.ttf',
    'mb': 'JetBrainsMono-Bold.ttf',
}
_fonts, _cmaps, _verified_chars = {}, {}, set()


def font(kind, size):
    key = (kind, int(round(size)))
    if key not in _fonts:
        _fonts[key] = ImageFont.truetype(os.path.join(HERE, 'fonts', FONT_FILES[kind]), key[1])
    return _fonts[key]


def covers(kind, ch):
    if kind not in _cmaps:
        _cmaps[kind] = TTFont(os.path.join(HERE, 'fonts', FONT_FILES[kind])).getBestCmap()
    return ord(ch) in _cmaps[kind]


def clamp(x, a=0.0, b=1.0):
    return max(a, min(b, x))


def ease(x):
    x = clamp(x)
    return x * x * (3.0 - 2.0 * x)


def eio(x):
    x = clamp(x)
    return 4.0 * x ** 3 if x < 0.5 else 1.0 - (-2.0 * x + 2.0) ** 3 / 2.0


def eout(x):
    x = clamp(x)
    return 1.0 - (1.0 - x) ** 3


def ramp(t, t0, d=0.4):
    return ease((t - t0) / d)


def window(t, t0, t1, d=0.35):
    return min(ramp(t, t0, d), ease((t1 - t) / d))


def lerp(a, b, u):
    return a + (b - a) * u


def lerp_col(c0, c1, u):
    u = clamp(u)
    return tuple(int(round(c0[i] + (c1[i] - c0[i]) * u)) for i in range(3))


class Canvas:
    def __init__(self):
        self.img = Image.new('RGB', (W, H), BG)
        self.d = ImageDraw.Draw(self.img)
        self.alpha = 1.0
        self._draw_bg_grid()

    def _draw_bg_grid(self):
        for gx in range(80, W - 79, 80):
            self.d.line((gx, 80, gx, H - 80), fill=GRID, width=1)
        for gy in range(80, H - 79, 80):
            self.d.line((80, gy, W - 80, gy), fill=GRID, width=1)

    def col(self, c, a=1.0):
        a = clamp(a * self.alpha)
        return tuple(int(BG[i] + (c[i] - BG[i]) * a) for i in range(3))

    def visible(self, a):
        return a * self.alpha > 0.004

    def runs(self, s, kind):
        fb = 'mb' if kind in ('gb', 'mb') else 'm'
        out = []
        for ch in s:
            k = kind if covers(kind, ch) else fb
            if (k, ch) not in _verified_chars:
                assert covers(k, ch), f'Missing glyph {ch!r} (U+{ord(ch):04X}) in {k}'
                _verified_chars.add((k, ch))
            if out and out[-1][1] == k:
                out[-1][0] += ch
            else:
                out.append([ch, k])
        return out

    def text_width(self, s, size, kind='g'):
        return sum(font(k, size).getlength(r) for r, k in self.runs(s, kind))

    def text(self, x, y, s, size, kind='g', color=INK, a=1.0, align='l'):
        w = self.text_width(s, size, kind)
        x = x - w / 2 if align == 'm' else x - w if align == 'r' else x
        if not self.visible(a):
            return w
        for r, k in self.runs(s, kind):
            self.d.text((round(x), round(y)), r, font=font(k, size), fill=self.col(color, a), anchor='ls')
            x += font(k, size).getlength(r)
        return w

    def line(self, pts, color, a=1.0, width=3, **kw):
        if self.visible(a):
            self.d.line(pts, fill=self.col(color, a), width=width, **kw)

    def ellipse(self, box, fill=None, outline=None, a=1.0, width=3):
        if not self.visible(a):
            return
        self.d.ellipse(
            box,
            fill=self.col(fill, a) if fill else None,
            outline=self.col(outline, a) if outline else None,
            width=width,
        )

    def rect(self, box, fill=None, outline=None, a=1.0, r=8, width=2):
        if not self.visible(a):
            return
        self.d.rounded_rectangle(
            box,
            r,
            fill=self.col(fill, a) if fill else None,
            outline=self.col(outline, a) if outline else None,
            width=width,
        )

    def arc(self, box, start, end, color, a=1.0, width=3):
        if self.visible(a):
            self.d.arc(box, start=start, end=end, fill=self.col(color, a), width=width)

    def checkmark(self, cx, cy, size, color, a=1.0, width=4):
        if not self.visible(a):
            return
        pts = [
            (cx - 0.45 * size, cy + 0.05 * size),
            (cx - 0.1 * size, cy + 0.4 * size),
            (cx + 0.48 * size, cy - 0.36 * size),
        ]
        self.d.line(pts, fill=self.col(color, a), width=width, joint='curve')

    def cross(self, cx, cy, size, color, a=1.0, width=4):
        if not self.visible(a):
            return
        d = 0.36 * size
        self.d.line((cx - d, cy - d, cx + d, cy + d), fill=self.col(color, a), width=width)
        self.d.line((cx - d, cy + d, cx + d, cy - d), fill=self.col(color, a), width=width)

    def header(self, kicker, right_tag='', a=1.0):
        self.text(90, 122, kicker, 40, 'mb', ACCENT, a, 'l')
        if right_tag:
            self.text(W - 90, 122, right_tag, 40, 'm', MUTED, a, 'r')
        self.line((90, 144, W - 90, 144), RULE, a, 2)

    def headline(self, lines, t, t0, t1, y=205):
        a = window(t, t0, t1, 0.32)
        if not self.visible(a):
            return
        dy = 12 * (1.0 - eout((t - t0) / 0.35))
        for i, s in enumerate(lines):
            self.text(90, y + i * 56 + dy, s, 46, 'gb' if i == 0 else 'g', INK if i == 0 else MUTED, a, 'l')


# ---------------------------------------------------------------------------
# Persistent Orders Number Line: k = 2, 3, ..., 19, →
# ---------------------------------------------------------------------------

ORDERS = list(range(2, 20)) + ['→']
ORDER_X0, ORDER_X1 = 208.0, 1790.0
ORDER_DX = (ORDER_X1 - ORDER_X0) / (len(ORDERS) - 1)


def order_x(idx):
    return ORDER_X0 + idx * ORDER_DX


def order_idx(k):
    return k - 2 if isinstance(k, int) else 18


def draw_number_line(c, y, scale=1.0, a=1.0, state=None):
    """Draw k = 2..19, -> with configurable state dict.

    state keys:
      yes2: float [0..1]
      no17: float [0..1]
      paper18: float [0..1]
      wall12: float [0..1]  (opacity of wall)
      wall_split: float [0..1] (0 = intact, 1 = shattered apart)
      sweep_pos: float or None (continuous k from 17 down to 5; nodes >= ceil(sweep_pos) up to 16 get ACCENT)
      accent5: float [0..1] (highlight accent on k = 5 so the newly reached order stands out)
      focus_k: float or None (highlight tick on k)
      show_labels: bool
      reveal_u: float [0..1] (left-to-right entrance)
    """
    if not c.visible(a):
        return
    st = state or {}
    r = 28.0 * scale
    rev = st.get('reveal_u', 1.0)
    yes2 = st.get('yes2', 0.0)
    no17 = st.get('no17', 0.0)
    paper18 = st.get('paper18', 0.0)
    wall12 = st.get('wall12', 0.0)
    wall_split = st.get('wall_split', 0.0)
    sweep_pos = st.get('sweep_pos', None)
    accent5 = st.get('accent5', 0.0)
    focus_k = st.get('focus_k', None)
    label_sz = max(40, int(round(40 * (0.85 + 0.15 * scale))))

    # Spine line
    x_end = lerp(ORDER_X0, ORDER_X1, ease(rev))
    c.line((ORDER_X0, y, x_end, y), RULE, a, max(2, int(round(4 * scale))))
    c.text(90, y + 13, 'k =', 40, 'mb', MUTED, a * ramp(rev, 0.0, 0.25), 'l')

    for i, val in enumerate(ORDERS):
        u_node = clamp((rev * 1.15 - i / len(ORDERS)) * 4.5)
        if u_node <= 0.01:
            continue
        na = a * ease(u_node)
        x = order_x(i)

        # Determine fill & outline
        fill = SURFACE
        outline = MUTED
        ow = max(2, int(round(3 * scale)))
        lbl_col = MUTED
        mode = 'open'

        if val == 2 and yes2 > 0.01:
            fill = lerp_col(SURFACE, YES_GREEN, yes2)
            outline = lerp_col(MUTED, YES_GREEN, yes2)
            lbl_col = lerp_col(MUTED, YES_GREEN, yes2)
            mode = 'yes'
        elif val == 17 and no17 > 0.01:
            fill = lerp_col(SURFACE, NO_RED, no17)
            outline = lerp_col(MUTED, NO_RED, no17)
            lbl_col = lerp_col(MUTED, NO_RED, no17)
            mode = 'no17'
        elif (val in (18, 19, '→')) and paper18 > 0.01:
            fill = lerp_col(SURFACE, NO_SOFT, paper18)
            outline = lerp_col(MUTED, NO_RED, paper18)
            lbl_col = lerp_col(MUTED, NO_RED, paper18)
            mode = 'paper'
        elif isinstance(val, int) and 5 <= val <= 16 and sweep_pos is not None:
            # Wave reaches node `val` as sweep_pos passes below val + 0.35
            if sweep_pos <= val + 0.35:
                sw = clamp((val + 0.35 - sweep_pos) / 0.45)
                target_col = lerp_col(ACCENT, (14, 52, 168), accent5) if val == 5 else ACCENT
                fill = lerp_col(SURFACE, target_col, sw)
                outline = lerp_col(MUTED, target_col, sw)
                lbl_col = lerp_col(MUTED, target_col, sw)
                if sw > 0.5:
                    mode = 'new5' if (val == 5 and accent5 > 0.3) else 'new'

        # Highlight ring for active focus_k (during w countdown)
        if focus_k is not None and isinstance(val, int) and abs(val - focus_k) < 0.5:
            ring_col = NO_RED if val < 5 else YES_GREEN
            c.ellipse((x - r - 9, y - r - 9, x + r + 9, y + r + 9), outline=ring_col, a=na, width=4)

        if mode == 'new5':
            c.ellipse((x - r - 9, y - r - 9, x + r + 9, y + r + 9), outline=ACCENT, a=na * accent5, width=4)

        if mode == 'paper':
            # Lighter "on paper" style: tinted fill + segmented dashed ring + subtle hatch
            c.ellipse((x - r, y - r, x + r, y + r), fill=fill, a=na)
            for seg in range(6):
                ang0 = seg * 60 + 8
                c.arc((x - r, y - r, x + r, y + r), ang0, ang0 + 38, outline, na, max(2, int(round(3 * scale))))
            c.line((x - r * 0.45, y + r * 0.45, x + r * 0.45, y - r * 0.45), NO_RED, na * paper18 * 0.55, 2)
        else:
            c.ellipse((x - r, y - r, x + r, y + r), fill=fill, outline=outline, a=na, width=ow)

        if mode == 'yes' and yes2 > 0.5:
            c.checkmark(x, y, r * 0.9, SURFACE, na * yes2, max(3, int(round(4 * scale))))
        elif mode == 'no17' and no17 > 0.5:
            c.cross(x, y, r * 0.85, SURFACE, na * no17, max(3, int(round(4 * scale))))
        elif mode == 'new':
            c.ellipse((x - r * 0.34, y - r * 0.34, x + r * 0.34, y + r * 0.34), fill=SURFACE, a=na)
        elif mode == 'new5':
            c.ellipse((x - r * 0.42, y - r * 0.42, x + r * 0.42, y + r * 0.42), fill=SURFACE, a=na)
            c.ellipse((x - r * 0.18, y - r * 0.18, x + r * 0.18, y + r * 0.18), fill=ACCENT, a=na)

        # Order label below node (always >= 40 px)
        c.text(x, y + r + 48 * (0.85 + 0.15 * scale), str(val), label_sz, 'mb', lbl_col, na, 'm')

    # Wall at 12 (between 11 and 12)
    if wall12 > 0.01:
        wx = (order_x(order_idx(11)) + order_x(order_idx(12))) / 2.0
        wh = 88.0 * scale
        if wall_split <= 0.01:
            wa = a * wall12
            c.rect((wx - 7, y - wh, wx + 7, y + wh), fill=NO_RED, a=wa, r=3)
            c.text(wx, y - wh - 18, 'method stops at 12', 40, 'gb', NO_RED, wa, 'm')
        else:
            sp = ease(wall_split)
            wa = a * wall12 * (1.0 - clamp(wall_split * 1.25))
            if wa > 0.01:
                c.rect((wx - 7 - 24 * sp, y - wh - 65 * sp, wx + 7 - 24 * sp, y - 6 - 65 * sp), fill=NO_RED, a=wa, r=3)
                c.rect((wx - 7 + 24 * sp, y + 6 + 65 * sp, wx + 7 + 24 * sp, y + wh + 65 * sp), fill=NO_RED, a=wa, r=3)


# ---------------------------------------------------------------------------
# Scenes
# ---------------------------------------------------------------------------

def pill(c, cx, cy, label, size, kind, fill, outline, text_col, a, pad_x=36, h=76):
    w = c.text_width(label, size, kind) + 2 * pad_x
    c.rect((cx - w / 2, cy - h / 2, cx + w / 2, cy + h / 2), fill=fill, outline=outline, a=a, r=10, width=2)
    c.text(cx, cy + size * 0.34, label, size, kind, text_col, a, 'm')


def s_question(c, t):
    # 0.0 - 9.5 s
    c.header('ERDŐS #881', 'THE QUESTION', ramp(t, 0.0, 0.3))

    # Sub-beats:
    # 0.0 - 3.2: Basis of order k (k dots on a line summing to large N)
    # 3.2 - 6.3: Minimal: delete any infinite part B, k sums break
    # 6.3 - 9.5: Can you delete an infinite part and still reach N with k + 1?
    c.headline(['Sum k numbers from A to hit every large integer.'], t, 0.0, 3.1)
    c.headline(['Minimal: delete any infinite part B, and k sums fail.'], t, 3.2, 6.2)
    c.headline(['Can some infinite deletion still work with k + 1 sums?'], t, 6.3, 9.5)

    # Number line picture of A on [180 .. 1740], y = 660
    ay = 690
    ax0, ax1 = 160, 1760
    c.line((ax0, ay, ax1, ay), RULE, ramp(t, 0.2), 4)
    c.text(ax0, ay + 54, '0', 40, 'm', MUTED, ramp(t, 0.2), 'm')
    c.text(ax1, ay + 54, 'N (large)', 40, 'mb', INK, ramp(t, 0.4), 'r')

    # Dots of set A along the line
    a_xs = [230, 330, 445, 590, 740, 910, 1070, 1210, 1345, 1490]
    b_indices = {2, 5, 7, 9}  # infinite tail part B deleted in phase 2/3
    del_u = ramp(t, 3.3, 0.6)
    kplus_u = ramp(t, 6.4, 0.6)

    for idx, dx in enumerate(a_xs):
        da = ramp(t, 0.15 + 0.04 * idx)
        in_b = idx in b_indices
        if in_b and del_u > 0:
            drop_y = ay + 95 * ease(del_u)
            fade = 1.0 - 0.65 * del_u
            c.ellipse((dx - 13, drop_y - 13, dx + 13, drop_y + 13), fill=SURFACE, outline=NO_RED, a=da * fade, width=3)
            c.cross(dx, drop_y, 16, NO_RED, da * fade, 3)
        else:
            chosen = (idx in (1, 4, 6)) if t < 3.2 else (idx in (1, 3, 6) and kplus_u < 0.5) or (idx in (0, 1, 3, 6) and kplus_u >= 0.5)
            col = ACCENT if chosen else INK
            c.ellipse((dx - 14, ay - 14, dx + 14, ay + 14), fill=col, a=da)

    c.text(230, ay - 36, 'A', 42, 'mb', INK, ramp(t, 0.3) * (1 - del_u), 'm')
    c.text(230, ay - 36, 'A \\ B', 42, 'mb', INK, del_u, 'm')
    if del_u > 0.1:
        c.text(1070, ay + 150, 'infinite part B deleted', 40, 'g', NO_RED, del_u, 'm')

    # Target dot N on right
    nx = 1660
    c.ellipse((nx - 18, ay - 18, nx + 18, ay + 18), fill=ACCENT, a=ramp(t, 0.4))

    # Phase 1 arcs (0.5..3.1): k terms summing cleanly to N
    p1 = window(t, 0.5, 3.2, 0.3)
    if p1 > 0.01:
        hops = [(330, 740), (740, 1070), (1070, nx)]
        for j, (sx, ex) in enumerate(hops):
            hu = ramp(t, 0.7 + 0.35 * j, 0.4)
            cx = (sx + ex) / 2
            arch = 120 + j * 35
            pts = []
            steps = 20
            for s in range(int(steps * hu) + 1):
                u = s / steps
                px = lerp(sx, ex, u)
                py = ay - math.sin(math.pi * u) * arch
                pts.append((px, py))
            if len(pts) >= 2:
                c.line(pts, ACCENT, p1, 5)
        pill(c, 960, 428, 'k terms from A  →  sum = N', 42, 'mb', ACCENT_SOFT, ACCENT, ACCENT, p1 * ramp(t, 0.95))

    # Phase 2 arcs (3.4..6.2): k terms fall short after B deleted
    p2 = window(t, 3.4, 6.2, 0.3)
    if p2 > 0.01:
        hops = [(330, 590), (590, 1070), (1070, 1410)]
        for j, (sx, ex) in enumerate(hops):
            hu = ramp(t, 3.35 + 0.22 * j, 0.32)
            arch = 115 + j * 30
            pts = []
            steps = 20
            for s in range(int(steps * hu) + 1):
                u = s / steps
                pts.append((lerp(sx, ex, u), ay - math.sin(math.pi * u) * arch))
            if len(pts) >= 2:
                c.line(pts, NO_RED, p2, 5)
        # Missing gap to N
        c.line((1410, ay, nx - 24, ay), NO_RED, p2 * ramp(t, 4.1), 4)
        c.cross(1535, ay - 45, 34, NO_RED, p2 * ramp(t, 4.1), 5)
        pill(c, 960, 428, 'k terms from A \\ B: misses N', 42, 'mb', NO_SOFT, NO_RED, NO_RED, p2 * ramp(t, 4.1))

    # Phase 3 arcs (6.4..9.5): k + 1 terms?
    p3 = ramp(t, 6.4, 0.35)
    if p3 > 0.01:
        hops = [(230, 330), (330, 590), (590, 1070), (1070, nx)]
        for j, (sx, ex) in enumerate(hops):
            hu = ramp(t, 6.6 + 0.28 * j, 0.35)
            arch = 85 + j * 34
            pts = []
            steps = 20
            for s in range(int(steps * hu) + 1):
                u = s / steps
                pts.append((lerp(sx, ex, u), ay - math.sin(math.pi * u) * arch))
            if len(pts) >= 2:
                c.line(pts, ACCENT, p3, 5)
        pill(c, 960, 428, 'k + 1 terms from A \\ B: always?', 42, 'mb', ACCENT_SOFT, ACCENT, ACCENT, p3 * ramp(t, 7.2))


def s_known(c, t):
    # 9.5 - 13.0 s
    c.header('ERDŐS #881', 'ONE WEEK AGO', ramp(t, 0.0, 0.3))
    c.headline(['Order 2: yes.', 'Orders 3 and up: unknown.'], t, 0.1, 3.5)

    rev = ramp(t, 0.0, 0.65)
    yes2 = ramp(t, 1.0, 0.5)
    draw_number_line(c, 560, scale=1.0, a=1.0, state={'reveal_u': rev, 'yes2': yes2})

    # Callout pill above order 2
    x2 = order_x(order_idx(2))
    ca = ramp(t, 1.2, 0.4)
    c.line((x2, 515, x2, 462), YES_GREEN, ca, 3)
    c.rect((x2 - 58, 394, x2 + 58, 460), fill=YES_SOFT, outline=YES_GREEN, a=ca, r=8, width=2)
    c.text(x2, 441, 'YES', 40, 'mb', YES_GREEN, ca, 'm')

    # Bracket over 3..->
    x3, xend = order_x(order_idx(3)), order_x(len(ORDERS) - 1)
    ua = ramp(t, 1.8, 0.45)
    c.line((x3, 690, x3, 712, xend, 712, xend, 690), MUTED, ua, 3)
    c.text((x3 + xend) / 2, 770, 'all unknown', 44, 'g', MUTED, ua, 'm')


def s_december(c, t):
    # 13.0 - 19.5 s
    c.header('ERDŐS #881', 'DECEMBER 2026', 1.0)
    c.headline(['4 Dec: Max Guillabert & C. Camelo — NO at 17 (Lean).'], t, 0.0, 3.2)
    c.headline(['7 Dec: 18+ on paper. Their method stops at 12.'], t, 3.3, 6.5)

    no17 = ramp(t, 0.4, 0.5)
    paper18 = ramp(t, 3.4, 0.55)
    wall12 = ramp(t, 4.4, 0.5)
    draw_number_line(
        c,
        560,
        scale=1.0,
        a=1.0,
        state={'yes2': 1.0, 'no17': no17, 'paper18': paper18, 'wall12': wall12},
    )

    # Callout at 17
    x17 = order_x(order_idx(17))
    a17 = ramp(t, 0.6, 0.4)
    c.line((x17, 515, x17, 456), NO_RED, a17, 3)
    c.rect((x17 - 150, 386, x17 + 150, 456), fill=NO_SOFT, outline=NO_RED, a=a17, r=8, width=2)
    c.text(x17, 436, 'NO · Lean', 40, 'mb', NO_RED, a17, 'm')

    # Callout at 18..->
    x18 = order_x(order_idx(18))
    xend = order_x(len(ORDERS) - 1)
    a18 = ramp(t, 3.7, 0.4)
    xm = (x18 + xend) / 2
    c.line((x18, 690, x18, 712, xend, 712, xend, 690), NO_RED, a18, 3)
    c.text(xm, 770, 'on paper', 42, 'g', NO_RED, a18, 'm')


def s_idea(c, t):
    # 19.5 - 29.0 s
    c.header('ERDŐS #881', 'THE IDEA', 1.0)
    c.headline(['Their set avoids 5-sums. Ours only avoids 2-sums.'], t, 0.0, 3.3)
    c.headline(['Plus CRT helpers, one per residue class, each > 6× all before.'], t, 3.35, 6.3)
    c.headline(
        [
            'That gets to 6. One more change gets to 5:',
            'throw away the few labels that collide, and count what is lost.',
        ],
        t,
        6.35,
        9.5,
    )

    # Smoothly dock number line from y=560 down to y=885 over 0..0.7s
    u_dock = eio(t / 0.7)
    ny = lerp(560, 885, u_dock)
    nscale = lerp(1.0, 0.78, u_dock)
    draw_number_line(
        c,
        ny,
        scale=nscale,
        a=1.0,
        state={'yes2': 1.0, 'no17': 1.0, 'paper18': 1.0, 'wall12': 1.0},
    )

    # Part A (0.35 .. 3.35): 5 -> 2 + special pairs
    pa = window(t, 0.35, 3.35, 0.32)
    if pa > 0.01:
        # Giant 5 -> 2 on left
        c.rect((120, 310, 800, 680), fill=SURFACE, outline=RULE, a=pa, r=12, width=2)
        c.text(260, 550, '5', 165, 'mb', MUTED, pa, 'm')
        c.line((205, 550, 315, 425), NO_RED, pa * ramp(t, 0.7), 8)
        c.text(445, 535, '→', 110, 'mb', INK, pa * ramp(t, 0.8), 'm')
        c.text(645, 550, '2', 165, 'mb', ACCENT, pa * ramp(t, 0.9), 'm')
        c.text(460, 638, 'max repeated sum size', 40, 'g', MUTED, pa, 'm')

        # Right side comparison cards
        c.rect((850, 310, 1800, 470), fill=SURFACE, outline=RULE, a=pa * ramp(t, 0.55), r=12, width=2)
        c.text(890, 378, 'before: no repeated sum of ≤ 5', 42, 'g', MUTED, pa * ramp(t, 0.55), 'l')
        for j in range(5):
            c.ellipse((905 + j * 55 - 12, 418 - 12, 905 + j * 55 + 12, 418 + 12), fill=FAINT, a=pa * ramp(t, 0.55))
        c.text(1210, 433, 'expensive', 40, 'm', MUTED, pa * ramp(t, 0.55), 'l')

        c.rect((850, 505, 1800, 680), fill=ACCENT_SOFT, outline=ACCENT, a=pa * ramp(t, 1.05), r=12, width=3)
        c.text(890, 570, 'ours: no repeated sum of 2', 44, 'gb', ACCENT, pa * ramp(t, 1.05), 'l')
        for j in range(2):
            c.ellipse((905 + j * 55 - 13, 622 - 13, 905 + j * 55 + 13, 622 + 13), fill=ACCENT, a=pa * ramp(t, 1.05))
        c.text(1020, 636, '+ rule on special pairs', 40, 'g', INK, pa * ramp(t, 1.3), 'l')

    # Part B (3.35 .. 6.35): Widely spaced helpers, each > 6x everything before it
    pb = window(t, 3.35, 6.35, 0.32)
    if pb > 0.01:
        c.rect((120, 310, 1800, 700), fill=SURFACE, outline=RULE, a=pb, r=12, width=2)
        hy = 535
        c.line((170, hy, 1740, hy), RULE, pb, 4)

        # Seed cluster on far left
        for sx in (185, 205, 224):
            c.ellipse((sx - 7, hy - 7, sx + 7, hy + 7), fill=MUTED, a=pb)
        c.text(204, hy + 52, 'base', 40, 'g', MUTED, pb, 'm')

        # Widely spaced helper dots
        hxs = [310, 490, 860, 1660]
        for idx, hx in enumerate(hxs):
            ha = pb * ramp(t, 3.55 + 0.32 * idx, 0.32)
            c.ellipse((hx - 17, hy - 17, hx + 17, hy + 17), fill=ACCENT, outline=SURFACE, a=ha, width=3)
            c.text(hx, hy + 56, f'h{idx + 1}', 40, 'mb', ACCENT, ha, 'm')
            prev_x = 224 if idx == 0 else hxs[idx - 1]
            if idx >= 1:
                # Curved > 6x bracket above span
                mx = (prev_x + hx) / 2
                bh = 55 + idx * 28
                c.arc((prev_x, hy - bh, hx, hy + bh), 195, 345, ACCENT, ha, 3)
                c.text(mx, hy - bh - 12, '> 6×', 42, 'mb', ACCENT, ha, 'm')

        c.text(960, 665, 'Chinese remainder theorem · one helper per residue class', 40, 'g', INK, pb * ramp(t, 4.5), 'm')

    # Part C (6.35 .. 9.5): Discard colliding labels, count what is lost -> order 5
    pc = ramp(t, 6.35, 0.32)
    if pc > 0.01:
        c.rect((120, 322, 1800, 705), fill=SURFACE, outline=RULE, a=pc, r=12, width=2)
        c.text(525, 392, 'random labels', 42, 'gb', INK, pc, 'm')

        ly = 500
        c.line((195, ly, 855, ly), RULE, pc, 3)
        drop_u = ramp(t, 6.85, 0.5)
        lxs = [235, 330, 425, 520, 615, 710, 805]
        collisions = {1, 4}
        for idx, lx in enumerate(lxs):
            if idx in collisions:
                dy = 48 * ease(drop_u)
                fade = 1.0 - 0.55 * drop_u
                c.ellipse((lx - 18, ly + dy - 18, lx + 18, ly + dy + 18), fill=SURFACE, outline=MUTED, a=pc * fade, width=3)
                c.cross(lx, ly + dy, 18, MUTED, pc * fade, 3)
            else:
                c.ellipse((lx - 18, ly - 18, lx + 18, ly + 18), fill=ACCENT, a=pc)
        c.text(525, 636, 'throw away colliding labels', 40, 'g', MUTED, pc * ramp(t, 6.85), 'm')

        c.text(940, 522, '→', 72, 'mb', ACCENT, pc * ramp(t, 7.05), 'm')

        ra = pc * ramp(t, 7.15)
        c.text(1385, 392, 'count what is lost', 42, 'gb', INK, ra, 'm')
        c.rect((1075, 448, 1695, 538), fill=ACCENT_SOFT, outline=ACCENT, a=ra, r=10, width=2)
        c.text(1385, 508, 'small bounded loss', 42, 'mb', ACCENT, ra, 'm')
        c.text(1385, 636, 'order 6  →  order 5', 46, 'mb', ACCENT, pc * ramp(t, 7.45), 'm')


def s_why5(c, t):
    # 29.0 - 38.0 s
    c.header('ERDŐS #881', 'WHY IT STOPS AT 5', 1.0)
    c.headline(['First: with w = k − 1, pick β = 8, θ = 9, γ = 8w − 2.'], t, 0.0, 1.45)
    c.headline(['8w − 2 ≥ 37 holds down to w = 5 (k = 6).'], t, 1.5, 3.95)
    c.headline(['At w = 4 (k = 5), new constants (β, θ, γ) = (10, 11, 38) pass.'], t, 4.0, 7.05)
    c.headline(['At w = 3 (k = 4), the construction breaks.'], t, 7.1, 9.0)

    if t < 4.0:
        # Step 1: w = 16 down to 5 (k = 6) with (8, 9, 8w - 2)
        if t < 1.5:
            w_val = 16
        elif t < 3.1:
            seq = list(range(16, 5, -1))  # 16..6 (11 values)
            idx = min(len(seq) - 1, int((t - 1.5) / 1.6 * len(seq)))
            w_val = seq[idx]
        else:
            w_val = 5
        k_val = w_val + 1
        lhs_val = 8 * w_val - 2

        draw_number_line(
            c,
            885,
            scale=0.78,
            a=1.0,
            state={'yes2': 1.0, 'no17': 1.0, 'paper18': 1.0, 'wall12': 1.0, 'focus_k': k_val if t >= 1.5 else None},
        )

        # Left card: three inequalities
        c.rect((110, 280, 910, 705), fill=SURFACE, outline=RULE, a=1.0, r=12, width=2)
        c.text(155, 344, 'old bounds (w = k − 1)', 40, 'g', MUTED, 1.0, 'l')
        ineqs = [
            ('θ ≥ β + 1', '9 ≥ 9', True),
            ('γ ≥ 4θ + 1', '8w − 2 ≥ 37', None),
            ('βw ≥ γ + 2', '8w = 8w', True),
        ]
        sub_u = ramp(t, 0.55, 0.4)
        for i, (lhs_s, rhs_s, is_ok) in enumerate(ineqs):
            yy = 442 + i * 96
            hi = i == 1
            c.text(155, yy, lhs_s, 46, 'mb' if hi else 'm', ACCENT if hi else INK, 1.0, 'l')
            c.text(500, yy, '→', 44, 'm', MUTED, sub_u, 'l')
            rw = c.text(560, yy, rhs_s, 44, 'mb' if hi else 'm', ACCENT if hi else YES_GREEN, sub_u, 'l')
            if is_ok:
                c.checkmark(560 + rw + 26, yy - 14, 24, YES_GREEN, sub_u, 4)

        # Right card: live countdown evaluator (all passing down to w = 5)
        rc_fill = SURFACE if t < 1.5 else YES_SOFT
        rc_out = RULE if t < 1.5 else YES_GREEN
        c.rect((955, 280, 1810, 705), fill=rc_fill, outline=rc_out, a=1.0, r=12, width=3)

        if t < 1.5:
            c.text(1382, 450, '8w − 2 ≥ 37', 72, 'mb', ACCENT, ramp(t, 0.65), 'm')
            c.text(1382, 550, 'old threshold: w ≥ 5', 46, 'g', INK, ramp(t, 0.9), 'm')
        else:
            c.text(1020, 425, f'w = {w_val}', 108, 'mb', INK, 1.0, 'l')
            c.text(1460, 415, f'(k = {k_val})', 54, 'mb', YES_GREEN, 1.0, 'l')
            expr = f'8·{w_val} − 2 = {lhs_val} ≥ 37'
            ew = c.text_width(expr, 52, 'mb')
            ex = 1382 - (ew + 44) / 2
            c.text(ex, 565, expr, 52, 'mb', YES_GREEN, 1.0, 'l')
            c.checkmark(ex + ew + 28, 548, 28, YES_GREEN, 1.0, 5)
            c.text(1382, 650, 'holds: reaches k = 6', 44, 'gb', YES_GREEN, 1.0, 'm')

    elif t < 7.1:
        # Step 2: w = 4 (k = 5) with new constants (10, 11, 38) passing
        draw_number_line(
            c,
            885,
            scale=0.78,
            a=1.0,
            state={'yes2': 1.0, 'no17': 1.0, 'paper18': 1.0, 'wall12': 1.0, 'focus_k': 5},
        )

        su = ramp(t, 4.15, 0.35)
        c.rect((110, 280, 910, 705), fill=SURFACE, outline=RULE, a=1.0, r=12, width=2)
        c.text(155, 344, 'w = 4: β = 10, θ = 11, γ = 38', 40, 'gb', ACCENT, 1.0, 'l')

        new_ineqs = [
            ('θ ≥ β + 1', '11 ≥ 11'),
            ('βw ≥ γ + 2', '40 ≥ 40'),
        ]
        for i, (lhs_s, rhs_s) in enumerate(new_ineqs):
            yy = 445 + i * 96
            c.text(155, yy, lhs_s, 46, 'm', INK, 1.0, 'l')
            c.text(470, yy, '→', 44, 'm', MUTED, su, 'l')
            rw = c.text(535, yy, rhs_s, 46, 'mb', YES_GREEN, su, 'l')
            c.checkmark(535 + rw + 28, yy - 14, 24, YES_GREEN, su, 4)

        pa = ramp(t, 4.5, 0.35)
        c.text(155, 640, 'planting step', 40, 'g', MUTED, pa, 'l')
        pw = c.text(470, 640, 'passes', 44, 'gb', YES_GREEN, pa, 'l')
        c.checkmark(470 + pw + 28, 626, 24, YES_GREEN, pa, 4)

        # Right card: w = 4 (k = 5) passing
        c.rect((955, 280, 1810, 705), fill=YES_SOFT, outline=YES_GREEN, a=1.0, r=12, width=3)
        c.text(1020, 412, 'w = 4', 108, 'mb', INK, 1.0, 'l')
        c.text(1460, 402, '(k = 5)', 54, 'mb', YES_GREEN, 1.0, 'l')
        c.text(1382, 514, 'two planted groups already', 42, 'g', INK, pa, 'm')
        c.text(1382, 568, 'exceed the target', 42, 'g', INK, pa, 'm')
        vw = c.text_width('holds: order 5 works', 44, 'gb')
        vx = 1382 - (vw + 42) / 2
        c.text(vx, 656, 'holds: order 5 works', 44, 'gb', YES_GREEN, pa, 'l')
        c.checkmark(vx + vw + 26, 642, 26, YES_GREEN, pa, 5)

    else:
        # Step 3: w = 3 (k = 4) failing
        draw_number_line(
            c,
            885,
            scale=0.78,
            a=1.0,
            state={'yes2': 1.0, 'no17': 1.0, 'paper18': 1.0, 'wall12': 1.0, 'focus_k': 4},
        )

        c.rect((110, 280, 910, 705), fill=SURFACE, outline=RULE, a=0.55, r=12, width=2)
        c.text(155, 344, 'w = 4: β = 10, θ = 11, γ = 38', 40, 'gb', MUTED, 0.55, 'l')
        for i, (lhs_s, rhs_s) in enumerate((('θ ≥ β + 1', '11 ≥ 11'), ('βw ≥ γ + 2', '40 ≥ 40'))):
            yy = 445 + i * 96
            c.text(155, yy, lhs_s, 46, 'm', MUTED, 0.55, 'l')
            c.text(470, yy, '→', 44, 'm', MUTED, 0.55, 'l')
            c.text(535, yy, rhs_s, 46, 'mb', MUTED, 0.55, 'l')
        c.text(155, 640, 'w = 4 (k = 5) passes', 40, 'g', MUTED, 0.55, 'l')

        fa = ramp(t, 7.15, 0.3)
        c.rect((955, 280, 1810, 705), fill=NO_SOFT, outline=NO_RED, a=1.0, r=12, width=3)
        c.text(1020, 412, 'w = 3', 108, 'mb', INK, 1.0, 'l')
        c.text(1460, 402, '(k = 4)', 54, 'mb', NO_RED, 1.0, 'l')
        c.text(1382, 514, 'groups of size 1:', 44, 'gb', NO_RED, fa, 'm')
        c.text(1382, 568, 'nothing left to randomise', 42, 'g', INK, fa, 'm')
        vw = c.text_width('fails: stops at k = 5', 44, 'gb')
        vx = 1382 - (vw + 42) / 2
        c.text(vx, 656, 'fails: stops at k = 5', 44, 'gb', NO_RED, fa, 'l')
        c.cross(vx + vw + 26, 642, 26, NO_RED, fa, 5)


def s_sweep(c, t):
    # 38.0 - 43.5 s
    c.header('ERDŐS #881', 'THE SWEEP', 1.0)
    c.headline(['The wall at 12 breaks. Orders 16 down to 5: NO.'], t, 0.1, 5.5)

    # Glide back up to hero y=560 over 0..0.65s
    u_up = eio(t / 0.65)
    ny = lerp(885, 560, u_up)
    nscale = lerp(0.78, 1.0, u_up)

    # Sweep runs 16 -> 6 over t = 0.7 .. 2.85, then 5 lands last over t = 3.05 .. 3.65
    if t < 0.7:
        sweep_pos = 17.0
    elif t < 2.85:
        sweep_pos = lerp(16.6, 5.95, ease((t - 0.7) / 2.15))
    elif t < 3.05:
        sweep_pos = 5.95
    elif t < 3.65:
        sweep_pos = lerp(5.95, 4.95, ease((t - 3.05) / 0.6))
    else:
        sweep_pos = 4.95

    wall_split = clamp((12.3 - sweep_pos) / 0.9) if sweep_pos < 12.3 else 0.0
    accent5 = ramp(t, 3.3, 0.35)

    draw_number_line(
        c,
        ny,
        scale=nscale,
        a=1.0,
        state={
            'yes2': 1.0,
            'no17': 1.0,
            'paper18': 1.0,
            'wall12': 1.0,
            'wall_split': wall_split,
            'sweep_pos': sweep_pos,
            'accent5': accent5,
        },
    )

    # Moving wavehead pulse during sweep
    if 0.7 <= t <= 3.7:
        k_cur = clamp(sweep_pos, 5.0, 16.5)
        wx = order_x(k_cur - 2.0)
        c.ellipse((wx - 44, ny - 44, wx + 44, ny + 44), outline=ACCENT, a=0.7, width=4)

    # Expanding cobalt ripple as order 5 lands last
    if 3.35 <= t <= 4.10:
        ru = (t - 3.35) / 0.75
        x5 = order_x(order_idx(5))
        rr = lerp(32, 46, eout(ru))
        c.ellipse((x5 - rr, ny - rr, x5 + rr, ny + rr), outline=ACCENT, a=0.85 * (1.0 - ru), width=4)

    # Lock bracket on 5..16 after sweep finishes
    lock_a = ramp(t, 3.75, 0.45)
    if lock_a > 0.01:
        x5, x16 = order_x(order_idx(5)), order_x(order_idx(16))
        c.line((x5, 495, x5, 468, x16, 468, x16, 495), ACCENT, lock_a, 4)
        pill(c, 960, 421, 'orders 5..16: NO (new)', 42, 'mb', ACCENT_SOFT, ACCENT, ACCENT, lock_a, pad_x=36, h=70)


def s_checked(c, t):
    # 43.5 - 49.0 s
    c.header('ERDŐS #881', 'CHECKED IN LEAN', 1.0)
    c.headline(['Verified by the Lean kernel.'], t, 0.0, 5.5)

    # Dock number line down to y=895 over 0..0.6s
    u_dock = eio(t / 0.6)
    ny = lerp(560, 895, u_dock)
    nscale = lerp(1.0, 0.78, u_dock)
    draw_number_line(
        c,
        ny,
        scale=nscale,
        a=1.0,
        state={'yes2': 1.0, 'no17': 1.0, 'paper18': 1.0, 'sweep_pos': 4.9},
    )

    # Theorem card (exact text from brief)
    ca = ramp(t, 0.2, 0.45)
    c.rect((90, 290, 1830, 620), fill=SURFACE, outline=ACCENT, a=ca, r=12, width=3)
    thm = [
        'theorem erdos_881_counterexample_ge_five :',
        '    ∀ k : ℕ, 5 ≤ k →',
        '      ∃ A : Set ℕ, 0 ∈ A ∧ IsMinimalAsymptoticAddBasisOfOrder k A ∧',
        '        ∀ B ⊆ A, B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \\ B) (k + 1)',
    ]
    for i, ln in enumerate(thm):
        la = ca * ramp(t, 0.35 + 0.18 * i, 0.35)
        c.text(122, 372 + i * 64, ln, 36, 'mb' if i == 0 else 'm', ACCENT if i == 0 else INK, la, 'l')

    # Verification stats (exact text from brief)
    sa = ramp(t, 1.3, 0.45)
    c.rect((90, 648, 1830, 790), fill=ACCENT_SOFT, outline=ACCENT, a=sa, r=10, width=2)
    c.text(960, 706, '31 Lean modules · 15,647 lines · checked by the Lean kernel', 42, 'gb', INK, sa, 'm')
    c.text(960, 764, 'axioms: propext, Classical.choice, Quot.sound', 40, 'm', ACCENT, sa, 'm')


def s_endcard(c, t):
    # 49.0 - 54.5 s
    # Glide number line up from y=895 to y=430 over 0..0.6s
    u_up = eio(t / 0.6)
    ny = lerp(895, 430, u_up)
    nscale = lerp(0.78, 1.0, u_up)

    c.text(90, 145, 'ERDŐS #881', 56, 'mb', INK, 1.0, 'l')
    tag = 'orders 3, 4: still open'
    tw = c.text_width(tag, 44, 'gb')
    bx0 = 1830 - tw - 68
    c.rect((bx0, 92, 1830, 166), fill=SURFACE, outline=INK, a=ramp(t, 0.25), r=10, width=3)
    c.text((bx0 + 1830) / 2, 144, tag, 44, 'gb', INK, ramp(t, 0.25), 'm')
    c.line((90, 192, W - 90, 192), RULE, 1.0, 2)

    draw_number_line(
        c,
        ny,
        scale=nscale,
        a=1.0,
        state={'yes2': 1.0, 'no17': 1.0, 'paper18': 1.0, 'sweep_pos': 4.9},
    )

    # Crisp 5-item legend centered symmetrically within [90, 1830]
    la = ramp(t, 0.45, 0.45)
    leg = [
        ('yes', YES_GREEN, '2: yes'),
        ('open', MUTED, '3–4: open'),
        ('new', ACCENT, '5–16: no, new'),
        ('no17', NO_RED, '17: no (Lean)'),
        ('paper', NO_RED, '18+: no (on paper)'),
    ]
    item_widths = [44 + c.text_width(txt, 40, 'g') for _, _, txt in leg]
    gap = (1700 - sum(item_widths)) / (len(leg) - 1)
    lx = 110.0
    ly = 605
    for i, (kind, col, txt) in enumerate(leg):
        cx = lx + 14
        if kind == 'open':
            c.ellipse((cx - 14, ly - 14, cx + 14, ly + 14), fill=SURFACE, outline=MUTED, a=la, width=3)
        elif kind == 'paper':
            c.ellipse((cx - 14, ly - 14, cx + 14, ly + 14), fill=NO_SOFT, a=la)
            for seg in range(6):
                ang0 = seg * 60 + 8
                c.arc((cx - 14, ly - 14, cx + 14, ly + 14), ang0, ang0 + 38, NO_RED, la, 2)
        else:
            c.ellipse((cx - 14, ly - 14, cx + 14, ly + 14), fill=col, a=la)
        c.text(lx + 40, ly + 14, txt, 40, 'g', INK, la, 'l')
        lx += item_widths[i] + gap

    # Credits card at bottom (safe margin >= 80px above H=1080)
    ca = ramp(t, 0.85, 0.5)
    c.rect((90, 685, 1830, 980), fill=SURFACE, outline=RULE, a=ca, r=12, width=2)
    c.text(960, 756, 'method: Max Guillabert + C. Camelo', 40, 'g', MUTED, ca, 'm')
    c.text(960, 822, 'found and formalised by Claude, Gemini and GPT, directed by Aadi', 40, 'g', INK, ca, 'm')
    c.text(960, 916, 'github.com/AAdityaisme/open-math-problem', 46, 'mb', ACCENT, ca, 'm')


SCENES = [
    ('question', s_question, 9.5),
    ('known', s_known, 3.5),
    ('december', s_december, 6.5),
    ('idea', s_idea, 9.5),
    ('why5', s_why5, 9.0),
    ('sweep', s_sweep, 5.5),
    ('checked', s_checked, 5.5),
    ('endcard', s_endcard, 5.5),
]
TOTAL = sum(d for _, _, d in SCENES)


def render(T):
    c = Canvas()
    t0 = 0.0
    for name, fn, dur in SCENES:
        if t0 - 0.001 <= T < t0 + dur or (name == SCENES[-1][0] and T >= t0):
            lt = T - t0
            c.alpha = 1.0
            fn(c, lt)
            break
        t0 += dur
    # Subtle cobalt progress hairline along bottom edge
    c.alpha = 1.0
    c.d.rectangle((0, H - 6, W * clamp(T / TOTAL), H), fill=ACCENT)
    return c.img


def timeline():
    t0, out = 0.0, []
    for name, _, d in SCENES:
        out.append((name, round(t0, 2), round(t0 + d, 2)))
        t0 += d
    return out


if __name__ == '__main__':
    if len(sys.argv) > 2 and sys.argv[1] == '--stills':
        outdir = sys.argv[2]
        os.makedirs(outdir, exist_ok=True)
        times = [x * 3 + 1.5 for x in range(int(TOTAL // 3) + 1) if x * 3 + 1.5 < TOTAL]
        if len(sys.argv) > 3:
            times += [float(a) for a in sys.argv[3:]]
        thumbs = []
        for T in times:
            im = render(T)
            im.save(os.path.join(outdir, f'{T:06.2f}.png'))
            thumbs.append((T, im.resize((480, 270), Image.LANCZOS)))
        cols = 5
        rows = math.ceil(len(thumbs) / cols)
        sheet = Image.new('RGB', (cols * 490 + 10, rows * 310 + 10), (24, 24, 28))
        dd = ImageDraw.Draw(sheet)
        for i, (T, th) in enumerate(thumbs):
            x, y = 10 + (i % cols) * 490, 10 + (i // cols) * 310
            sheet.paste(th, (x, y))
            dd.text((x, y + 274), f'{T:5.1f}s', font=font('m', 22), fill=(220, 220, 220))
        sheet_path = os.path.join(HERE, 'contact-sheet.png')
        sheet.save(sheet_path)
        print('timeline:', timeline())
        print('wrote', len(thumbs), 'stills to', outdir, 'and', sheet_path)
    else:
        import imageio_ffmpeg

        out = os.path.join(HERE, 'erdos881.mp4')
        n = int(round(TOTAL * FPS))
        w = imageio_ffmpeg.write_frames(
            out,
            (W, H),
            fps=FPS,
            codec='libx264',
            pix_fmt_in='rgb24',
            pix_fmt_out='yuv420p',
            macro_block_size=1,
            quality=None,
            output_params=['-crf', '20', '-preset', 'slow', '-tune', 'animation', '-movflags', '+faststart', '-an'],
        )
        w.send(None)
        for i in range(n):
            w.send(np.asarray(render(i / FPS)).tobytes())
            if i % 300 == 0:
                print(f'{i}/{n}', flush=True)
        w.close()
        print(out, TOTAL)
