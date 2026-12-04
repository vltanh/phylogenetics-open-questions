# Exact breakpoint labelling on a fixed phylogenetic tree

This draft answers `grappa.2`. The exact solver labels every internal vertex of a supplied tree under the source breakpoint objective on signed single-chromosome orders. Contracting adjacencies present in every leaf preserves the global optimum. For total breakpoint budget `K`, there are at most `K` remaining markers in a nonzero circular instance and `K+1` in a linear instance. The tree dynamic program uses a subset transform to avoid scanning every pair of candidate orders in each message.

Run `python -B checks/verify.py` from this directory. The tests compare global optima with exhaustive assignments, verify a local trap, and solve a six-leaf, 500-marker example after shrinking it to five markers. Read the [paper](docs/paper.pdf), [TeX source](docs/paper.tex), [research record](docs/RESEARCH.md), and [submission notes](SUBMISSION.md).

Bernard Moret, Stacia Wyman, David Bader, Tandy Warnow and Mi Yan posed the question. OpenAI Codex assisted with source review, the proofs, the reference solver, exact synthetic checks and Lean statements under The-Anh Vu-Le's direction.
