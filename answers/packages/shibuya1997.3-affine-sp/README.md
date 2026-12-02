# Exact affine-gap enumeration and parametric multiple alignment

This package answers `shibuya1997.3` for global multiple alignment and one affine parameter. Each row pair is scored after deleting columns with two gaps. The graph records the relative order of the rows' last residues, which preserves gap runs across deleted columns. A separate count identifies Shibuya and Imai's classes of departures from a reference alignment. The paper proves completeness of threshold enumeration and the one-parameter diagram, including alignments optimal only at a breakpoint.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Source audit](docs/sources.md) and [credits](docs/CREDITS.md).
- [Exact Python implementation](scripts/affine_sp.py) and [exhaustive checker](checks/verify.py).
- [Draft Lean targets](lean/AffineSP/Core.lean) and [standalone Palomar sources](palomar-source.zip).

## Run a small instance

Use Python 3.10 or later. Save this JSON as `input.json`.

```json
{"words": ["AB", "CD", "C"], "gap_open": [0, 1], "gap_extend": 1, "mismatch": 3}
```

A score field is either a constant or a pair `[intercept, slope]`. A gap run of length `r` costs `gap_open + r * gap_extend`. The example's envelope changes at parameter 1.

```sh
python scripts/affine_sp.py input.json --interval 0 3
python scripts/affine_sp.py input.json --value 1 --epsilon 2 --list-alignments
python checks/verify.py
```

Intervals are open and each endpoint or breakpoint has a singleton entry. The optional alignment listing outputs the nonempty column masks, where bit 0 denotes the first row. Counts include every optimal physical alignment. Fractional inputs and outputs use exact arithmetic.

To restrict to class `D_i`, add `"reference"` with the column masks and `"departures": i` to the JSON. For a restricted fixed-parameter list, `--global-baseline` measures `--epsilon` from the unrestricted optimum. By default, a threshold is relative to the requested class's optimum. Optional `pair_weights` follow lexicographic row-pair order. The Python interface also exposes `possible_columns` for near-optimal residue groups.

The implementation builds all reachable states. The graph can be large when the number of rows grows. The paper gives the asymptotic output bound after preprocessing, plus an implicit ranked enumeration using Eppstein's general path algorithm. The Python tool implements threshold listing, including all ties, and the exact optimizer diagram.

## Lean draft

The toolchain is Lean `v4.37.0-rc1`. The manifest pins Mathlib and transitive dependencies. Ten draft statements remain unfinished. Lean compilation and Comparator were deferred. The standalone archive includes the manuscript, both Palomar draft modules, configuration, checker and a SHA-256 manifest.
