# erdos881.mp4: a short explainer film

A 54.5-second, 1920×1080, 30 fps H.264 film with a generated soundtrack, explaining the Erdős #881 counterexample construction for orders `k ≥ 5` and its Lean 4 verification.

## Rebuild

From this folder (needs `uv`; ffmpeg comes from the `imageio-ffmpeg` wheel):

```sh
uv run --no-project --with pillow --with numpy --with imageio-ffmpeg --with fonttools sh -c 'python film.py && python music.py'
```

- `film.py` draws frames one at a time with Pillow and pipes them straight to ffmpeg (`erdos881.mp4`). Run `python film.py --stills DIR` to export PNG stills every 3 seconds and `contact-sheet.png`.
- `music.py` synthesises a 54.5 s stereo soundtrack with numpy (no external samples) and muxes it into `erdos881.mp4`.
- `fonts/` is not in the repository: put `SpaceGrotesk-Bold.ttf`, `SpaceGrotesk-Medium.ttf`, `JetBrainsMono-Bold.ttf` and `JetBrainsMono-Regular.ttf` there (both families are under the SIL Open Font License 1.1).
