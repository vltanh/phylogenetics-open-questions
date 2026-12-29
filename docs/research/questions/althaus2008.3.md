# Exact linked-site parsimony with arbitrary mutation costs and multiple recombinations

For any prescribed number of reticulations, exact linked-site reconstruction allows asymmetric nonnegative rational mutation matrices. On a single binary topology with $N$ vertices, $r$ reticulations, $q$ states and $L$ sites, the evaluator finds an attaining history in $O(L2^r(Nq^2+r))$ arithmetic operations. Global search enumerates ordered topologies. A finite shared length bound handles arbitrary unary subdivisions even with positive diagonal costs.

Direct topology scores retain every selected arc. Under arbitrary unary subdivision, zero diagonals allow shortest-path completion. For general nonnegative matrices a common chain length per arc suffices, bounded independently of site count. The topology and length searches can be exponential.

[Paper](../../../answers/packages/althaus2008.3-linked-parsimony/docs/paper.pdf) · [Proof map](../../../answers/packages/althaus2008.3-linked-parsimony/docs/FORMALIZATION.md)
