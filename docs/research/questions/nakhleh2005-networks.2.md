# Quadratic routes and polynomial-delay enumeration of temporal phylogenetic networks

The ranked nearest-neighbour interchange graph of binary tree-child networks has diameter Θ(n²) in every feasible reticulation tier. A polynomial-time parent rule of quadratic depth gives duplicate-free enumeration with polynomial space and delay and at most three moves between outputs. Between tiers the count can vary monotonically. A greedy order gives polynomial-delay enumeration without repetitions of unranked binary temporal topologies, even allowing stacks when every branching vertex retains an ordinary child.

The traversal uses the ranked moves of Moulton and Spillner and a separate unranked event generator. Lean verifies the cluster-chain bounds, parent existence, profile obstruction and greedy extension criterion for decorated events. The network correspondence, polynomial evaluation, delay and space bounds are manuscript arguments. No shortest-path or sampling guarantee is asserted.

[Paper](../../../answers/packages/nakhleh2005-networks.2-temporal-traversal/docs/paper.pdf) · [Proof map](../../../answers/packages/nakhleh2005-networks.2-temporal-traversal/docs/FORMALIZATION.md)
