# Species-tree reconstruction by combined-loss parsimony at hard polytomies

The [draft paper](docs/paper.pdf) decomposes Vernot and colleagues' exact combined-loss score over the child partitions of a species tree. The dynamic program returns a minimizing tree and the number of tied topologies. Under the unit combined-loss model, a hard star minimizes the total when every family represents every species. Incomplete families can favor a resolved tree.

Run `python3 checks/solve.py checks/example.json` to see an inference example. Supply `taxa` and `gene_trees`; each gene leaf is a species label and each fork is a list of two subtrees. Labels may repeat among gene leaves. Optional fields `allowed_clades`, `required_clades`, and `max_degree` restrict the species tree. A null score and tree with zero count mean the constraints are infeasible.

Run `python3 checks/verify.py` and `python3 checks/independent.py` for the exact comparisons. The [source audit](SOURCE_AUDIT.md) covers the published PCC model and [formalization correspondence](docs/FORMALIZATION.md) identifies the proved statements. The [standalone archive](submission/palomar-submission.tar.gz) includes the pinned toolchain metadata and proofs. From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`.
