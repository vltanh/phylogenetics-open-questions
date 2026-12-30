# Conflict resolution for duplication and loss in tree-child networks

Conflict resolution computes the exact Pareto frontier of duplication and loss scores over displayed trees of a rooted binary tree-child network. A relaxed score table stores minimum loss at each duplication count. A disagreement between parental choices determines a branch. The search takes at most $2^{r+1}-1$ calls for $r$ reticulations and returns an optimum for any nonnegative linear combination of the costs.

Gene labels may repeat or omit species. Loss starts at the image of the gene root. Each frontier vector can use its own switching. The dynamic program on the network takes $O(2^r |N|m^2)$ arithmetic operations for $m$ gene leaves. The contribution is the conflict-resolution method for combined costs.

[Paper](../../../answers/packages/wawerka2022.5-weighted-loss-profiles/docs/paper.pdf) · [Proof map](../../../answers/packages/wawerka2022.5-weighted-loss-profiles/docs/FORMALIZATION.md)
