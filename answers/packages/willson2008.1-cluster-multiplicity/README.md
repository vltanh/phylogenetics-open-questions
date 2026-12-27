# Reconstructing normal networks from repeated character supports

The [draft paper](docs/paper.pdf) answers [willson2008.1](../../../questions/willson2008.1.json) under Willson's binary Simple Homoplasy Model. Every nonroot vertex has more than \(b\) sites originating there with full descendant-cluster support. Each nonempty false support appears at most \(b\) times. Thresholding the column supports then gives the topology, a compatibility test, and the realized ancestral states of all sites, including sites with losses. An ambiguity on six vertices shows the strict threshold is sharp.

Run `python3 checks/verify.py` and `python3 checks/independent.py` from this directory for the exact executable checks. Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/` for the proofs and axiom audit. The [formalization correspondence](docs/FORMALIZATION.md) and [source audit](docs/SOURCE_AUDIT.md) describe their scope.
