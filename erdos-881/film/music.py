"""Synthesises the 54.5 s soundtrack for erdos881.mp4 and muxes it in.

No external samples or audio files are used. Everything is generated with numpy:
- Tactile glass-marimba ostinato + warm harmonic pad in D, 120 BPM (0.25 s eighth-note grid).
- Two-step descent during w = 16 -> 5, w = 4 pass, and w = 3 fail (30.5 - 38.0 s).
- Dynamic & harmonic peak during the sweep when the wall at 12 breaks and 5 lands last (38.0 - 43.5 s).
- Open D-A-E suspension on the end card (49.0 - 54.5 s).
"""
import os
import subprocess
import wave

import imageio_ffmpeg
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SR = 44100
DUR = 54.5


def hz(midi):
    return 440.0 * 2.0 ** ((midi - 69) / 12.0)


def mallet(midi, dur_s, amp, bright=1.0):
    n = int(dur_s * SR)
    t = np.arange(n) / SR
    f = hz(midi)
    atk = 1.0 - np.exp(-t * 280.0)
    body = (
        np.sin(2.0 * np.pi * f * t) * np.exp(-t * 3.4)
        + 0.32 * bright * np.sin(2.0 * np.pi * 2.0 * f * t) * np.exp(-t * 7.5)
        + 0.14 * bright * np.sin(2.0 * np.pi * 3.0 * f * t) * np.exp(-t * 14.0)
        + 0.08 * bright * np.sin(2.0 * np.pi * 4.0 * f * t) * np.exp(-t * 22.0)
    )
    fade = np.minimum((dur_s - t) / 0.04, 1.0)
    return amp * atk * fade * body


def pad_chord(midis, dur_s, amp, attack=0.6, release=0.8):
    n = int(dur_s * SR)
    t = np.arange(n) / SR
    env = np.minimum(t / attack, 1.0) * np.minimum((dur_s - t) / release, 1.0)
    env = env * env * (3.0 - 2.0 * env)
    sig = np.zeros(n)
    for idx, m in enumerate(midis):
        f = hz(m)
        det = 1.0 + (idx - (len(midis) - 1) / 2.0) * 0.0012
        sig += (
            0.75 * np.sin(2.0 * np.pi * f * det * t)
            + 0.25 * np.sin(2.0 * np.pi * 2.0 * f * det * t)
        )
    sig /= max(1, len(midis))
    return amp * env * sig


def thump(dur_s, f0, f1, amp):
    n = int(dur_s * SR)
    t = np.arange(n) / SR
    freq = f1 + (f0 - f1) * np.exp(-t * 24.0)
    phase = 2.0 * np.pi * np.cumsum(freq) / SR
    env = (1.0 - np.exp(-t * 400.0)) * np.exp(-t * 9.0)
    return amp * env * np.sin(phase)


def add(mix, start_s, mono, pan=0.0):
    i = int(round(start_s * SR))
    if i >= len(mix) or i < 0:
        return
    mono = mono[: len(mix) - i]
    gL = np.cos((pan + 1.0) * np.pi / 4.0)
    gR = np.sin((pan + 1.0) * np.pi / 4.0)
    mix[i : i + len(mono), 0] += mono * gL
    mix[i : i + len(mono), 1] += mono * gR


def render():
    n = int(round(DUR * SR))
    mix = np.zeros((n, 2))

    # 1. Warm harmonic pads synced to story beats (D=50, F=53, F#=54, G=55, A=57, Bb=58, C=60)
    chords = [
        (0.0, 9.5, [38, 50, 57, 62, 64], 0.16),       # Question: open Dsus2
        (9.5, 3.5, [38, 50, 57, 62, 65], 0.19),       # Known: D minor
        (13.0, 6.5, [34, 46, 53, 58, 62], 0.21),      # December: Bbmaj7 (shift)
        (19.5, 9.5, [36, 48, 55, 60, 64], 0.22),      # Idea: C6/9 (brighter)
        (29.0, 9.0, [33, 45, 52, 57, 60], 0.23),      # Why 5: A minor 7 tension
        (38.0, 5.5, [38, 50, 57, 62, 66, 69, 73], 0.42),  # SWEEP PEAK: full Dmaj7/Lydian!
        (43.5, 5.5, [38, 50, 57, 62, 66], 0.22),      # Checked: calm resolved Dmaj
        (49.0, 5.5, [38, 50, 57, 64, 69], 0.17),      # End card: open D5/9 (still open)
    ]
    for t0, d, notes, amp in chords:
        add(mix, t0, pad_chord(notes, d + 0.35, amp, attack=0.5, release=0.9), 0.0)

    # 2. Geometric glass-marimba ostinato on 0.25 s eighth-note grid
    grid = 0.25
    steps = int(DUR / grid)
    dorian_pat = [62, 64, 69, 67, 64, 60, 62, 69]     # D4 E4 A4 G4 E4 C4 D4 A4
    lydian_pat = [62, 66, 69, 74, 73, 69, 66, 64]     # D4 F#4 A4 D5 C#5 A4 F#4 E4

    for s in range(steps):
        t = s * grid
        idx = s % 8
        pan = ((idx / 7.0) - 0.5) * 0.45

        if t < 9.5:
            # Question: sparse curious pattern (beats 0, 2, 3, 5, 6)
            if idx in (0, 2, 3, 5, 6):
                add(mix, t, mallet(dorian_pat[idx], 0.9, 0.22, bright=0.8), pan)
        elif t < 13.0:
            # Known: steady pulse, bright ping on order 2 at 10.5 s
            if idx % 2 == 0 or idx == 5:
                add(mix, t, mallet(dorian_pat[idx], 0.9, 0.25, bright=0.9), pan)
        elif t < 19.5:
            # December: darker Bb/F ostinato
            dec_pat = [58, 62, 65, 69, 65, 62, 60, 58]
            if idx in (0, 1, 3, 4, 6):
                add(mix, t, mallet(dec_pat[idx], 0.85, 0.26, bright=0.75), pan)
        elif t < 25.85:
            # Idea (5->2 and CRT): wide-interval CRT leaps
            crt_pat = [60, 72, 64, 76, 67, 79, 64, 72]
            if idx % 2 == 0 or idx == 5:
                add(mix, t, mallet(crt_pat[idx], 0.9, 0.26, bright=1.1), pan)
        elif t < 29.0:
            # Idea (filter collisions -> order 5): crisp fifths & drop-filter pulse
            flt_pat = [64, 67, 72, 67, 64, 69, 72, 74]
            if idx in (0, 2, 4, 5, 7):
                add(mix, t, mallet(flt_pat[idx], 0.85, 0.25, bright=1.05), pan)
        elif t < 30.5:
            # Why 5 setup
            if idx in (0, 2, 4, 6):
                add(mix, t, mallet(dorian_pat[idx] + 12, 0.8, 0.24, bright=1.0), pan)
        elif t < 38.0:
            # Two-step bounds + w = 4 pass + w = 3 fail handled below
            pass
        elif t < 43.5:
            # SWEEP PEAK: rapid cascading 16th-note shimmer!
            pass
        elif t < 49.0:
            # Checked: calm crisp verification fifths
            if idx in (0, 3, 6):
                add(mix, t, mallet(lydian_pat[idx], 1.1, 0.23, bright=0.85), pan)
        else:
            # End card: gentle thinning out
            if t < 52.7 and idx in (0, 4):
                add(mix, t, mallet(62 if idx == 0 else 69, 1.4, 0.19, bright=0.7), pan)

    # 3. Why 5 pulses (30.5 - 38.0 s): w = 16 -> 5 pass, w = 4 pass, w = 3 fail
    w_times = np.linspace(30.5, 32.1, 11, endpoint=False)  # w = 16..6
    for i, tw in enumerate(w_times):
        note = 76 - i
        add(mix, tw, mallet(note, 0.45, 0.28, bright=1.1), -0.25 + 0.05 * i)
    # w = 5 (k = 6) hold at 32.1 s
    add(mix, 32.1, mallet(69, 0.9, 0.32, bright=1.2), 0.0)
    # w = 4 (k = 5) new constants pass at 33.0 s
    add(mix, 33.0, mallet(69, 1.2, 0.30, bright=1.15), -0.2)
    add(mix, 33.12, mallet(74, 1.3, 0.34, bright=1.25), 0.2)
    add(mix, 34.25, mallet(78, 1.0, 0.26, bright=1.15), 0.0)
    # w = 3 (k = 4) fail thud at 36.1 s
    add(mix, 36.1, thump(0.55, 115.0, 48.0, 0.34), 0.0)
    add(mix, 36.1, mallet(59, 0.9, 0.22, bright=0.5), 0.0)

    # 4. SWEEP PEAK (38.0 - 43.5 s): Wall shatter + 16 -> 6 arpeggio + 5 lands last + lock chord
    add(mix, 38.1, thump(0.7, 130.0, 42.0, 0.45), 0.0)
    # Wall breaks around 39.65s as wave crosses 12
    add(mix, 39.65, thump(0.65, 160.0, 46.0, 0.50), 0.0)
    # 11 steps for orders 16 -> 6 over 38.7 .. 40.85 s
    sweep_notes = [83, 81, 79, 78, 76, 74, 73, 71, 69, 67, 66]
    for i, m in enumerate(sweep_notes):
        ts = 38.7 + i * (2.15 / len(sweep_notes))
        pan = 0.5 - (i / 10.0) * 0.9
        add(mix, ts, mallet(m, 0.9, 0.36, bright=1.35), pan)
        add(mix, ts, mallet(m - 12, 0.9, 0.24, bright=1.1), pan * 0.5)
    # Order 5 lands last on tonic D at 41.35 s, then lock chime at 41.75 s
    add(mix, 41.35, mallet(62, 1.6, 0.42, bright=1.35), -0.45)
    add(mix, 41.35, mallet(74, 1.6, 0.34, bright=1.35), -0.45)
    add(mix, 41.75, mallet(62, 1.8, 0.38, bright=1.25), -0.2)
    add(mix, 41.75, mallet(74, 1.8, 0.35, bright=1.3), 0.2)
    add(mix, 41.75, mallet(78, 1.8, 0.28, bright=1.2), 0.0)

    # Subtle ping-pong delay for depth
    for delay_s, gain in ((0.375, 0.24), (0.75, 0.10)):
        d = int(delay_s * SR)
        mix[d:] += gain * mix[:-d, ::-1]

    # Global fade in / out and soft limiting
    t_arr = np.arange(n) / SR
    env = np.minimum(t_arr / 0.35, 1.0) * np.minimum((DUR - t_arr) / 2.2, 1.0)
    mix *= env[:, None]
    peak = np.abs(mix).max()
    if peak > 0:
        mix = np.tanh(mix / peak * 1.35) * 0.78
    assert len(mix) == n and np.isfinite(mix).all() and np.abs(mix).max() < 1.0
    return mix


def main():
    mix = render()
    wav = os.path.join(HERE, 'soundtrack.wav')
    with wave.open(wav, 'wb') as w:
        w.setnchannels(2)
        w.setsampwidth(2)
        w.setframerate(SR)
        w.writeframes((mix * 32767).astype('<i2').tobytes())
    mp4 = os.path.join(HERE, 'erdos881.mp4')
    tmp = os.path.join(HERE, 'erdos881.tmp.mp4')
    subprocess.run(
        [
            imageio_ffmpeg.get_ffmpeg_exe(),
            '-loglevel', 'error',
            '-y', '-i', mp4, '-i', wav,
            '-map', '0:v', '-map', '1:a',
            '-c:v', 'copy', '-c:a', 'aac', '-b:a', '192k',
            '-movflags', '+faststart', tmp,
        ],
        check=True,
    )
    os.replace(tmp, mp4)
    os.remove(wav)
    rms = float(np.sqrt((mix ** 2).mean()))
    sweep_rms = float(np.sqrt((mix[int(38.0 * SR) : int(43.5 * SR)] ** 2).mean()))
    print(f'soundtrack {DUR:.1f} s, peak {np.abs(mix).max():.2f}, rms {rms:.3f}, sweep_rms {sweep_rms:.3f}')


if __name__ == '__main__':
    main()
