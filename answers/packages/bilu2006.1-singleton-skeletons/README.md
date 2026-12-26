# Exact singleton completion and skeleton search for MSAS

This manuscript addresses [Bilu, Agarwal and Kolodny's singleton-skeleton question](../../../questions/bilu2006.1.json). Strongly connected regions give exact independent subproblems for a fixed long skeleton. To recover a global optimum, the search combines independent length-class optima when their row orders are compatible, or excludes one of the pairs in a mixed-cycle witness. Freezing the best long-only skeleton can give an arbitrarily small fraction of the optimum. Exact completion remains NP-complete after one common anchor with at most two singleton segments per row.

- [Manuscript PDF](docs/paper.pdf), [TeX](docs/paper.tex), and [primary sources](docs/SOURCES.md)
- [Synthetic executable checks](checks/verify.py) and [formalization scope](docs/FORMALIZATION.md)
- [Standalone archive](submission/bilu2006.1-singleton-skeletons-palomar.zip) and [SHA-256](submission/SHA256SUMS)

Run `python3 checks/verify.py` from this directory. From `lean`, run `lake build` and `lake env lean scripts/Audit.lean`. Segment preprocessing and benchmark runtime are separate empirical questions. See [credits](docs/CREDITS.md) for attribution.
