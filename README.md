# makefun-png-squeeze

[![make.fun · png-squeeze-01-run-20261127](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/tatsuya-fukuoka/makefun-png-squeeze/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/tatsuya-fukuoka/makefun-png-squeeze/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)

## What it is

A lossless PNG re-encoder. For every screenshot instance it is given, it
writes back the smallest PNG it can produce. The decoded pixels are
identical to the original, so nothing is lost, only bytes.

## How it works

1. **Colour-type reduction.** The image is inspected and moved to the
   cheapest colour type that can still represent it exactly, for example
   palette or greyscale instead of full RGBA when the content allows it,
   and dropping an alpha channel that is fully opaque.
2. **Per-row filter choice.** Each scanline gets its own PNG filter
   (None, Sub, Up, Average or Paeth), picked to make the data as
   compressible as possible.
3. **Custom deflate.** Compression is done by our own deflate
   implementation in `deflate.ts`, rather than a stock zlib, so we can
   search harder for a smaller stream.

## Running it

```
node main.ts
```

By default it reads inputs from `/input` and writes results to `/output`.
To use other locations, set the environment variables instead:

```
MAKEFUN_INPUT_DIR=./in MAKEFUN_OUTPUT_DIR=./out node main.ts
```
