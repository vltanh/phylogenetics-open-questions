# Certifying protected regions in EGMA gap-block refinement

A draft partial answer to
[wang2005-alignment.3](../../../questions/wang2005-alignment.3.json).
It gives an exact local objective for a fixed gap-block geometry, a
minimum-cut certificate for safely protecting existing matches, and a
counterexample to protecting a region on local consistency alone.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Reference implementation](checks/screen.py) and [independent checks](checks/verify.py)
- [Lean model](lean/RegionScreen/Model.lean) and [draft statements](lean/RegionScreen/Results.lean)
- [Standalone Palomar source archive](submission/wang2005-alignment.3-safe-region-screening-palomar.zip) and [SHA-256](submission/SHA256SUMS)

Run the checks from this directory with Python 3.

    python3 checks/verify.py
    python3 checks/package.py --check

For a fixed geometry, the program tests whether any allowed subset of
rows can improve the score while breaking an already supported
regional pair. It uses the candidate geometry and pairwise library
supplied to it. The default family includes row subsets satisfying the
source-gap test. An optional per-row radius limits the intervening
residues. Native destination rules can shrink that family.

The Lean model states ten unfinished proof targets. It describes the
displacement identity, pair terms, parity condition, normalization,
and examples. Lean compilation and Comparator are deferred.
