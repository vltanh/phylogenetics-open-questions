# Robinson–Foulds profiles for parsimony subtree moves

The draft answers sul2008.3 with a maximum-parsimony SPR search guided by exact half-RF distances. Every placement for a fixed oriented prune has an exact parsimony score, a radius from the incumbent, and an optional distance to a fixed reference. Two passes of score messages and single-split distance updates give the whole profile. It supports nearest strict improvement and optional equal-score diversification away from a reference.

The draft also gives a binary-character alignment for every taxon count from five onward in which exactly one tree improves on the incumbent. That tree is one leaf-SPR move away at maximum RF distance. All intermediate-distance minima have worse scores. This gives a sharp obstruction to fixed small RF caps and a threshold for a uniform penalty on long moves.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary sources and scope](docs/RESEARCH.md)
- [Exact reference implementation](src/rf_profile.py) and [synthetic checks](checks/verify.py)
- [Draft Lean and Palomar notes](SUBMISSION.md), [standalone archive](submission.zip), [SHA-256](submission.zip.sha256)

Seung-Jin Sul, Suzanne Matthews, and Tiffani L. Williams posed the question. OpenAI Codex assisted with source review, proofs, code, checks and Lean statements under The-Anh Vu-Le’s direction. Lean and Comparator were deferred.
