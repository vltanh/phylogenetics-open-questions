# Exact search with a host-switch budget

For undated cophylogeny with a reticulate host network and parasite tree, the algorithm enumerates switched child arcs, host donor and receiver edges, and the receiver arrival type. A timing test on host events and switching parents makes it possible to optimize the remaining placements by a tree dynamic program. It minimizes the cost within a selected switch budget, reconstructs a dated witness, and gives a computable lower bound for the unrestricted optimum.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary source audit](SOURCE_AUDIT.md)
- [Reference implementation](checks/solve.py) and [exhaustive comparison](checks/verify.py)
- [Lean definitions](lean/BoundedSwitch/Defs.lean) and [Lean proofs](lean/BoundedSwitch/Main.lean)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256 digest](submission/SHA256SUMS)

Run `python checks/verify.py` from the package directory. The check compares capped optima with exhaustive complete candidates and tests all parasite dates. The algorithm permits receiver endpoint arrival as in the source. It assumes unrestricted input dates and uses the source's shortest-path convention. The runtime is polynomial at each fixed switch budget, with an exponent depending on the budget. Hard date windows and parasite reticulations are outside the proved algorithm.

The pinned Lean package proves the interval extension, the full timing equivalence and the off-budget certificate. The combinatorial search, local cost recurrence and complexity bound have manuscript proofs.

Ran Libeskind-Hadas and Michael Charleston formulated the question. The-Anh Vu-Le directed the catalogue research. OpenAI Codex derived the result and drafted the manuscript, reference code and Lean proofs.
