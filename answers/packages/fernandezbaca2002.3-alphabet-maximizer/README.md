# Alphabet sizes maximizing the expected number of alignment regions

This package studies catalogue question `fernandezbaca2002.3`. It uses the original global pair-alignment score with IID uniform letters, match reward 1, nonnegative mismatch and space penalties, and zero gap-opening penalty.

The draft proves a logarithmic lower bound on the number of full-dimensional regions when both the alphabet size and the expected total number of matches grow. Combining it with a uniform longest-common-subsequence bound gives $O(n^2/\log^2 n)$ as a restriction on every maximizing alphabet size. An exact finite algorithm attains and computes all maximizers for $n\ge3$ by summing over equality partitions with rational weights. Its checks give unique maximizers 6, 7 and 7 for lengths 3, 4 and 5. The square-root scale remains open.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex).
- [Primary sources and scope](docs/sources.md).
- [Exact finite checks](checks/verify.py) and [recorded output](checks/results.json).
- [Draft Lean definitions](lean/AlphabetMaximizer/Core.lean), [challenge](lean/palomar/AlphabetMaximizer/Challenge.lean), and [solution](lean/palomar/AlphabetMaximizer/Solution.lean).
- [Standalone pinned source archive](palomar-source.zip).

Run `python checks/verify.py` from this directory to regenerate the exact computations and check their recorded output. It uses Python's standard library. Expected region counts are compared using rational arithmetic. The program checks exact region counts against exhaustive diagonal-pairing enumeration for every match matrix through length 3.

The Lean `Challenge` and `Solution` are manuscript-aligned drafts. All eight target proofs contain `sorry`. Lean and Comparator compilation are deferred. The accompanying archive includes the project pins, metadata, checks and manuscript.

David Fernández-Baca, Timo Seppäläinen and Giora Slutzki posed the question. The-Anh Vu-Le directed the work. OpenAI Codex assisted with the argument, checks, and draft Lean statements. A separate Codex agent independently reviewed the mathematical proof.
