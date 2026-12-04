# Exact search with a host-switch budget

For undated cophylogeny with a reticulate host network and parasite tree, this draft enumerates switched child arcs, host donor and receiver edges, and the receiver arrival type. A timing test on host events and switching parents makes it possible to optimize the remaining placements by a tree dynamic program. It minimizes the cost within a selected switch budget, reconstructs a dated witness, and gives a computable lower bound for the unrestricted optimum.

- [Draft manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary source audit](SOURCE_AUDIT.md)
- [Reference implementation](checks/solve.py) and [exhaustive comparison](checks/verify.py)
- [Lean draft definitions](lean/BoundedSwitch/Defs.lean) and [six theorem targets](lean/BoundedSwitch/Main.lean)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256 digest](submission/SHA256SUMS)

Run `python checks/verify.py` from the package directory. The check compares 28 capped optima against 6,929 complete candidates with all parasite dates in the feasibility test. The algorithm permits receiver endpoint arrival as in the source. It assumes unrestricted input dates and uses the source's shortest-path convention. The runtime is polynomial at each fixed switch budget, with an exponent depending on the budget. Hard date windows and parasite reticulations are outside the proved algorithm.

The Lean environment pins `v4.37.0-rc1`, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and all transitive revisions. The six Lean theorem proofs remain explicitly unfinished. The manuscript gives the cost dynamic program and its running-time proof. Lean compilation and Comparator were deferred.

Ran Libeskind-Hadas and Michael Charleston formulated the question. The-Anh Vu-Le directed the catalogue research. OpenAI Codex derived the result and drafted the manuscript, reference code and Lean statements.
