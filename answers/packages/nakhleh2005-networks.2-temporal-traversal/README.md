# Quadratic routes and polynomial-delay enumeration of temporal phylogenetic networks

The ranked nearest-neighbour interchange graph of binary tree-child networks has diameter Θ(n²) in every feasible reticulation tier. A polynomial-time parent rule of quadratic depth gives duplicate-free enumeration with polynomial space and delay and at most three moves between outputs. Between tiers the count can vary monotonically. A greedy order gives polynomial-delay enumeration without repetitions of unranked binary temporal topologies, even allowing stacks when every branching vertex retains an ordinary child.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Standalone source](submission/palomar-source.zip) · [Comparator](lean/palomar/TemporalTraversal/comparator.json)

## Model and scope

[Nakhleh and Wang](https://www.cs.rice.edu/~nakhleh/Papers/LNCS_TCSB05.pdf#page=17) ask for efficient network-space traversal in Section 7. For `nakhleh2005-networks.2`, the local moves are the rNNI* moves of [Moulton and Spillner](https://doi.org/10.1007/s00285-025-02265-2). A state is a full ranked chain. A move changes just one interior family. Fixing every event type can split the graph into components. For the tree, reticulation, tree profile on four labels, the first pair determines the component.

Unranked generation uses a temporal realization with equality along arcs entering reticulations and strict increase on ordinary arcs. A leaf can be the ordinary child of a branching vertex. The generator supports caps on the number of reticulations in each synchronous component. The inputs to `checks/unranked.py` are the leaf count, total reticulation budget and component cap. The default cap of one gives tree-child networks.

The traversal uses the ranked moves of Moulton and Spillner and a separate unranked event generator. Lean verifies the cluster-chain bounds, parent existence, profile obstruction and greedy extension criterion for decorated events. The network correspondence, polynomial evaluation, delay and space bounds are manuscript arguments. No shortest-path or sampling guarantee is asserted.

## Reproduction

Run from the package root with Python 3.10 or later and the pinned Lean toolchain.

```sh
python3 -B checks/sync_palomar.py --check
(cd lean && lake build)
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
python3 -B checks/verify.py
python3 -B checks/check_paths.py
python3 -B checks/package.py
sha256sum -c MANIFEST.sha256
```

The declaration audit follows the library, including helpers, and Solution proofs transitively. The permitted axioms are propositional extensionality, quotient soundness and classical choice. Comparator checks exported statements and proofs with Lean, NanoDa and verified con-ron. Only the isolated Challenge contains proof placeholders. The TeX references in numbered proofs are compared with dependencies extracted from Lean.

`checks/traverse.py` constructs the paths, polynomial-time parent and reverse walk. The executable checks compare components using deleted-rank signatures, test every parent toward a chosen target on small tiers and examine monotone changes of count. Unranked checks compare greedy outputs against all event orders by canonical vertex names computed from the resulting directed arcs and leaf labels.

Luay Nakhleh and Li-San Wang posed the question. Vincent Moulton and Andreas Spillner introduced the ranked moves and representation. The-Anh Vu-Le directed the work. OpenAI Codex assisted with the mathematics, formalization, implementation and self-review.
