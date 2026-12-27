# Robinson–Foulds profiles for parsimony subtree moves

The draft addresses `sul2008.3` with a maximum-parsimony SPR search guided by exact half-RF distances. Every placement for a fixed oriented prune has an exact parsimony score, a radius from the incumbent, and an optional distance to a fixed reference. Score messages and single-split distance updates give the whole profile. It supports nearest strict improvement and optional equal-score diversification away from a reference.

The draft also gives a binary-character alignment for every taxon count from five onward in which exactly one tree improves on the incumbent. That tree is one leaf-SPR move away at maximum RF distance. All intermediate-distance minima have worse scores. This gives a sharp obstruction to fixed small RF caps and a threshold for a uniform penalty on long moves.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary sources and scope](docs/RESEARCH.md)
- [Exact reference implementation](src/rf_profile.py), [synthetic checks](checks/verify.py) and [independent SPR oracle](checks/verify_independent.py)
- [Lean and Palomar notes](SUBMISSION.md), [standalone archive](submission.zip), [SHA-256](submission.zip.sha256)
