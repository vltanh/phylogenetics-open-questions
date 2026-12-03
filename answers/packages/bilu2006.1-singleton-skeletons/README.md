# Exact singleton completion and skeleton search for MSAS

This draft addresses [bilu2006.1](../../../questions/bilu2006.1.json).
For a fixed long-segment skeleton, strongly connected regions give
the exact independent singleton subproblems. The full search
combines separate long and singleton optima when their row
precedence is compatible. Otherwise it branches on concrete pairs
from a precedence cycle. The draft gives an unbounded relative
loss from freezing the best long-only skeleton, and proves
NP-completeness of singleton completion even after a shared
anchor with two singleton segments per row.

[Draft PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Prior work](docs/SOURCES.md) · [Credits](docs/CREDITS.md)

Run `python3 checks/verify.py` for the independent synthetic
enumeration. The guarantees concern the original compressed
segment matching graph and its column-additive objective.
Benchmark runtime and preprocessing are outside the scope.

The [standalone Palomar archive](submission/bilu2006.1-singleton-skeletons-palomar.zip)
includes the code, paper, dependency locks and ten unfinished Lean
proof targets. Lean and Comparator compilation are deferred.
