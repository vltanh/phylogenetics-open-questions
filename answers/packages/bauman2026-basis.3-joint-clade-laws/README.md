# Joint local laws for clade counts under Yule growth

The manuscript gives the exact joint count law for fixed marked clade sizes, exact per-leaf mixed cumulants above a weighted order threshold, and joint lattice local limit and saddlepoint laws. It also gives the local laws for fixed integer linear scores. The exact recurrence applies at any positive leaf count.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](docs/SOURCE_AUDIT.md) and [credits](docs/CREDITS.md)
- [Finite probability and saddlepoint checks](checks/verify.py)
- [Lean scope](docs/FORMALIZATION.md) and [source archive](submission/palomar-submission.tar.gz)

Run `python3 checks/verify.py` from the package root. From `lean/`, run `lake build CladeLaws CladeLaws.Solution` and `lake env lean scripts/Audit.lean`. Lean covers the exact finite PGF, its formal reduction, and the support rotations and positive variance of the fixed-size block law.
