# Quartet certificates for global weighted least-squares trees

This partial answer to [warnow1999.10](../../../questions/warnow1999.10.json) gives an exact search without sequential taxon addition for complete pairwise dissimilarities, fixed positive weights, and nonnegative edge lengths. Quartet residual bounds certify splits shared by every global optimum. When a candidate has `k` uncertified splits, at most `(2k + 1)!!` fixed-topology fits suffice. A separate error margin gives polynomial-time recovery of a generating topology and the unique globally optimal binary topology near an additive metric.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior-work audit](docs/SOURCES.md)
- [Exact rational small-tree checks](checks/verify.py)
- [Draft Lean statements](lean/CertifiedWeightedLs/Main.lean) and [Palomar metadata](lean/palomar/CertifiedWeightedLs/formalization.yaml)
- [Standalone Palomar source archive](palomar-certified-weighted-ls.tar.gz)

The executable checks enumerate binary trees by unordered splits and compare pruning with exact nonnegative rational least-squares fits on a five-leaf example. The polynomial-time regime requires the explicit error margin, and the broader parsimony and model-violation questions remain open in this draft.

The standalone project pins Lean and Mathlib. Twelve theorem obligations remain unfinished. The graph proofs for the span and exchange lemmas, split characterization of refinements, BUILD, and the complexity of the optimization subroutines are stated or justified in the manuscript. Lean and Comparator compilation were deferred.

Tandy Warnow posed the question. The-Anh Vu-Le directed the work. OpenAI Codex with GPT-6.2 prepared the mathematical draft, executable checks, and Lean statements.
