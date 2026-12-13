# Active-state reduction for fixed-character phylogenetic number

This draft addresses [goldberg1996-phylogenetic-number.1](../../../questions/goldberg1996-phylogenetic-number.1.json). It compresses each component of the active-state graph, obtains fixed-parameter tractability and polynomial subfamilies, and gives a sharp obstruction to transferring all positive results from the observed-label-only variant. The full fixed-character and fixed-component-bound classification remains open in this draft.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary sources and prior-work audit](docs/SOURCES.md)
- [Finite checks](checks/verify.py), using Python 3
- [Lean statement draft](lean/ActivePhylogeny/Main.lean) and [Palomar metadata](lean/palomar/ActivePhylogeny/formalization.yaml)

The finite checker tests active signatures, wildcard recoloring, the graphic rank certificates in small examples, and the explicit nine-species witness. The manuscript gives the parameterized algorithm and the polynomial matroid construction. The `lean/` directory is a standalone project with pinned dependencies. It formalizes the graph and state-count definitions and drafts eight theorem statements. Proof bodies are unfinished. The runtime statements and the polynomial two-column reduction appear in the manuscript. Lean compilation, kernel verification, and Comparator replay are deferred.

Goldberg, Goldberg, Phillips, Sweedyk and Warnow posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the reductions, examples, finite checker and draft package.
