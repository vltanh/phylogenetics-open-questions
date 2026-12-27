# Indegree-weighted reticulation paths encode semi-binary orchard networks

For [reichling2026.1](../../../questions/reichling2026.1.json), the [paper](docs/paper.pdf) gives a polynomial reconstruction from the multiset of all vertex rows. Store the leaf path counts and paths to reticulations weighted by endpoint indegree minus one. A bit indicates whether the root is a parent. The bit can be omitted when the root is binary. A collision at outdegree four explains the root restriction. The competitor may have stacks and need not be an orchard.

The [compact decoder](src/peeling.py) uses `compact` and `peel`. The [reduction decoder](src/encoding.py) uses `encode` and `decode` with a separate unweighted coordinate. In each case pass the same label order and the same `root_bits` option to the encoder and decoder. Set `root_bits=False` for binary roots and singletons only.

Run `python3 -B checks/verify.py` to compare reconstruction with labelled graph isomorphism and the row updates with direct reductions. See the [proof map](docs/FORMALIZATION.md), [Lean checks](lean/README.md), [sources](docs/RESEARCH.md) and [archives](SUBMISSION.md).
