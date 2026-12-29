# Approximation and score parameterization on tree-child networks

Exact softwired scoring is NP-hard and fixed-parameter tractable in the network level. On binary tree-child networks, the draft gives deterministic score decision in $2^{O(k)}$ times a polynomial and randomized polynomial $O(\sqrt{\log n})$ approximation for any observed alphabet. Even for a binary character, every fixed factor below $8\sqrt{5}-15$ is excluded for polynomial-time algorithms unless P = NP.

The parameter $k$ is the score budget. Each reticulation has a path of ordinary arcs to a taxon in a tree-child network. The proof uses disjoint paths to charge exceptional parent choices to changes, followed by a reduction to Almost 2-SAT. The negative result applies to temporal normal networks.

[Manuscript](../../../answers/packages/frohn2025-2approximation.4-cover-reduction/docs/paper.pdf) · [Formalization](../../../answers/packages/frohn2025-2approximation.4-cover-reduction/docs/FORMALIZATION.md) · [Source analysis](../../../answers/packages/frohn2025-2approximation.4-cover-reduction/SCOPE.md)
