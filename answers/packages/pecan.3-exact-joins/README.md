# Exact joins and loss-only annealing for Enredo adjacency groups

A legal exact join order can leave more bundles than another order even when the Enredo graph is fixed. The draft gives a three-bundle counterexample and an exact algorithm for the minimum number of remaining bundles across arbitrary fixed snapshots with the stated occurrence data. It uses the original four-distinct-ends rule and works on paths and cycles of compatible bundle ends. Exact joining needs no pass cutoff. A separate annealing rule determines all possible classes of parallel bundles when signed anchor strings differ only by deletion from observed, mutually incomparable templates.

- [Draft manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary source audit](SOURCE_AUDIT.md)
- [Exact reference implementation](checks/solve.py) and [independent exhaustive checks](checks/verify.py)
- [Draft Lean definitions](lean/EnredoJoins/Defs.lean) and [eight theorem statements](lean/EnredoJoins/Main.lean)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Run `python checks/verify.py` from the package directory. The implementation takes signed ports and physical occurrence identifiers and returns explicit join trees. The tests compare terminal bundle counts to exhaustive joins, including cyclic inputs, repeated anchor groups and strand reversals. A separate function reports all admissible template assignments for each observed word. The draft does not fit the remaining Enredo graph parameters or evaluate alignments of empirical genomes.

The Lean and Palomar sources pin Lean at `v4.37.0-rc1` and Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with pinned transitive dependencies. All eight theorem proofs are explicitly unfinished. Lean compilation and Comparator are deferred. The prose proof for projecting retained physical rows to path and cycle components and the runtime analysis are outside these Lean targets.

Question `pecan.3` comes from the Conclusions of Paten, Herrero, Beal, Fitzgerald and Birney (2008). The-Anh Vu-Le directed the catalogue work. OpenAI Codex derived the results and drafted the manuscript, executable checks and Lean targets.
