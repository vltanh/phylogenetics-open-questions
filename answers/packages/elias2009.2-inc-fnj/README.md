# Fast Neighbor Joining in absolutely fast-converging incremental reconstruction

The [draft paper](docs/paper.pdf) combines Fast Neighbor Joining with constrained incremental reconstruction on disjoint short-distance cliques. The cliques may have any size. The algorithm takes quadratic time and space given a distance matrix, permits saturated long distances, and has an explicit JC4 sample bound for positive bounded-edge binary trees.

Run `python3 checks/check.py` and `python3 checks/independent.py` for the reference and independent tests. The [source audit](docs/SOURCE_AUDIT.md) identifies the published components and the native constrained-INC replay. The [formalization correspondence](docs/FORMALIZATION.md) describes the verified scope. From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean` to check the proofs. The [standalone source archive](submission/palomar-submission.tar.gz) includes the manuscript, implementation, and pinned Lean project.
