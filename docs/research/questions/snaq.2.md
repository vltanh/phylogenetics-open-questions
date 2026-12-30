# snaq.2

## Joint split constraints in level-one quartet searches

[Julia search](../../../answers/packages/snaq.2-constrained-search/constraints.jl) · [Fitting experiment](../../../answers/packages/snaq.2-constrained-search/checks/verify.jl)

On a binary level-one species network, display of a split on any subset of the taxa is constant or depends on one parental choice. A reference tree and one flip per reticulation decide whether a single switching displays every required split and avoids every forbidden split. The test returns a switching or a conflict of size at most two. A Julia implementation screens SNaQ proposals before numerical fitting. On a fixed test list, fitting the surviving eighth gives the same feasible scores and minimizers as fitting first.

The rules describe unrooted partial splits on named species. They may overlap. The algorithm also tests individual display in some, every or no switching. The comparison of minima assumes the same candidate list and scores. The local search is heuristic. The implementation supports the SNaQ repeated-allele workflow and does not fit arbitrary unresolved individual stars.

[Paper](../../../answers/packages/snaq.2-constrained-search/docs/paper.pdf) · [Proof map](../../../answers/packages/snaq.2-constrained-search/docs/FORMALIZATION.md)
