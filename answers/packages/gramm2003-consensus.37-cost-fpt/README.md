# An exact cost-parameter algorithm for restricted tandem repeat history

**Partial answer to [gramm2003-consensus.37](../../../questions/gramm2003-consensus.37.json).** The cost-bounded decision problem for one-copy histories, fixed boundaries, and fixed-length words at every vertex is fixed-parameter tractable under unit Levenshtein or Hamming distance. For budget $K$, the ordered list has at most $2K+1$ relevant runs of consecutive identical terminals. A banded prefix-vector dynamic program on each surviving tree works even when the cost of an edge allows insertions and deletions. This answers the cost-parameter direction raised in the thesis. The EPTAS question remains open.

[Draft PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Sources and proof inventory](RESEARCH.md) · [Standalone Palomar source archive](submission/palomar-source.tar.gz)

Run `python checks/verify.py` from this package directory to compare the banded and Hamming algorithms against explicit word-label optimization. The finite replay checks both whether the original budget is attainable and whether it is optimal.

The standalone Lean project pins Lean 4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. It contains six draft statements with matching Challenge and Solution signatures and six unfinished library proofs. Lean compilation and Comparator were deferred. The complexity analysis appears in the paper.

Jens Gramm posed the question. Deep Jaitly, Paul Kearney, Guohui Lin and Bin Ma gave the precise restricted model and its PTAS. The-Anh Vu-Le directed this work. OpenAI Codex compared the sources and drafted the new proofs, manuscript, finite checks and Lean statements.
