# Verification scope

Lean proves the rooted distance identity on binary trees, path existence from a marked forest, the visibility test and its recursive traversal, the additive optimum comparison and the equality criterion. The approximation bounds assume a feasible forest of cost at most twice optimum. The word-RAM transfer theorems require programs satisfying output contracts. The implementation costs and the Red-Blue algorithm are outside the kernel proof.

Cluster projections encode restrictions. Splitting a block crossing a cut and grafting at a least containing cluster give the opposite distance inequalities. The proof treats a singleton marker separately. The tree traversal uses block counts to identify spans, and every marked forest projects to a singleton lift or a common visible lift.

The [finite checks](../checks/verify.py) enumerate feasible partitions of pairs of rooted binary trees through five leaves. They test every possible placement of the extra label, including the singleton placement. The path check verifies the moved and host clusters, both restrictions and the final topology. A separate search builds the graph of trees sharing a pendant restriction and the same residual restriction, then computes shortest paths by breadth-first search.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.
