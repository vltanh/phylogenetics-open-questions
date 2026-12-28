# Status

**Original question `nakhleh2005-networks.1`: Partial.**

**Claimed new scoped result:** counting distinct nonempty proper softwired clusters is #P-complete on binary temporal normal networks. The hard family has at most two reticulations per root-to-leaf path, contemporaneous leaves and `r=|X|-2`. Consequently unrestricted counting is #P-hard.

## Established in the draft

1. A concrete binary network construction for every loopless multigraph.
2. An exact count of distinct proper clusters, including a complete disjoint-family coding.
3. A one-query independent-set reduction with explicit integer decoder and polynomial bit complexity.
4. Literal switched paths and their descendant interpretation in Lean.
5. Temporal, acyclic and shortcut-free certificates, generic complete unary-contraction transfer, the cluster count and the reduction in source-reviewed Lean.
6. Independent switching checks and a separately reviewed proof/source correspondence.

## Published background

- Tree counting was already addressed by Linz, St. John and Semple (2013); it is not a new result here.
- Polynomial-time cluster membership for tree-child networks is published background, used only for #P membership on that restricted class.
- #P-completeness of counting independent sets is standard published complexity background.

## Remaining

- Membership and a precise counting-class classification for unrestricted softwired-cluster counting.
- General useful exact enumeration algorithms beyond structural restrictions.
- Independent human priority review and mathematical review.
- Lean elaboration, kernel replay, executed axiom audit and Palomar Comparator/NanoDa.

No compiler or kernel verification has been performed. The manuscript's finite normalization iteration, compact binary degree bookkeeping and complexity-class machinery are explicitly distinguished from the principal formal counting targets. The generic suppression transfer and literal graph core are proved, not assumed. No external submission has been made.

The strong restricted hardness result is recorded now rather than extending this question indefinitely. The catalogue remains Partial.
