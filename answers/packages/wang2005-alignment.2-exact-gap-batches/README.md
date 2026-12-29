# Exact score reuse and safe gap-block batches for EGMA

Draft partial answer to
[wang2005-alignment.2](../../../questions/wang2005-alignment.2.json).
It gives an exact update for cached library scores after a round of gap-block
relocations, optimizes a noninteracting batch of moves on disjoint column
windows, and proves a hardness result for supplied unrestricted batches.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior work audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Reference implementation](checks/refine.py) and [verification](checks/verify.py)
- [Lean model](lean/GapBatches/Model.lean) and [draft results](lean/GapBatches/Results.lean)
- [Standalone Palomar source archive](submission/wang2005-alignment.2-exact-gap-batches-palomar.zip) and [SHA-256](submission/SHA256SUMS)

Run the checks from this directory with Python 3.

    python3 checks/verify.py
    python3 checks/package.py --check

The reference implementation uses a fixed menu of width-preserving rotations,
residue positions, and explicit local source and destination guards. For moves
with another length policy the paper gives the normalization test. The general
batch hardness result uses the supplied-library and supplied-menu model.
Running or modifying the historical Java executable and assessing its native
speed remain outside the evidence of this draft.

The Lean files have nine explicit unfinished proof targets. Lean compilation
and Comparator are deferred. Toolchain and dependencies are pinned in the
included project.
