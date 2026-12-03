# Exact refinement from a pool of beam-through candidates

A draft partial answer to [cao2005.4](../../../questions/cao2005.4.json).
It gives exact optimization of Cao, Xiao and Peng's beam area rate for
full-height cuts, an exact component algorithm for additive area across
disjoint partial-height occurrences, and NP-completeness for either criterion
in a restricted partial-height model.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Reference algorithms](checks/refine.py) and [finite checks](checks/verify.py)
- [Lean model](lean/BeamRefinement/Model.lean) and [nine draft results](lean/BeamRefinement/Results.lean)
- [Standalone Palomar source](submission/cao2005.4-compatible-beam-refinement-palomar.zip) and [SHA-256](submission/SHA256SUMS)

Run the checks from this directory with Python 3.

    python3 checks/verify.py
    python3 checks/package.py --check

The reference algorithms take zero-based sequence positions and candidate
widths. One exact optimizer permits alternative overlapping full-height
candidates, and the partial-height area optimizer assumes a pool with
disjoint candidate intervals in each row. The user or an upstream
application supplies candidate placements and assesses biological quality.

The nine Lean targets have unfinished proofs. Lean and Comparator builds
are deferred. The dependency manifest pins the toolchain and Mathlib tree.
