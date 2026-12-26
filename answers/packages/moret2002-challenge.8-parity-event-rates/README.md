# Identifying inversion and transposition counts from signed genome parities

This draft partially addresses `moret2002-challenge.8`. Under the uniform
signed circular cut model, three pairwise parity correlations identify
the unrooted tree and the separate edgewise expectations of inversions,
transpositions and inverted transpositions. The paper gives a finite
replicate guarantee and shows that the parity summaries require
quadratically many replicates in the marker count in a fixed testing
regime. The results concern an idealized model. Campanulaceae historical
event frequencies remain an empirical question.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior work](RESEARCH.md)
- [Finite checks](checks/verify.py)
- [Draft Lean statements](lean/ParityEvents/Main.lean)
- [Standalone pinned Palomar archive](submission.zip)

Run the finite checks with `python -B checks/verify.py`.
The Lean draft has seven unfinished proofs. It states the concrete
anchored parity moves, rank and separation, the path moment identity,
the inversion and its deterministic error propagation, and the inverse
norm order. Statistical concentration, the quartet reconstruction,
and the testing lower bound remain in the manuscript. Lean and
Comparator compilation were deferred.

Bernard M. E. Moret and Tandy Warnow posed the question. OpenAI Codex
derived and drafted the results under The-Anh Vu-Le's direction.
