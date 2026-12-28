# Marking invisible splits in four-tree hybridization

For four rooted binary input trees, adding a leaf at every invisible split gives a tight compact display at the same rank. At rank r there are at most r invisible splits. A constructive search with a budget of b suitable matches on a reduced witness takes $2^{O(k)}b!\operatorname{poly}(n)$ time. With ancestry width at most w on each selected pair of occurrence sets, the factorial can be replaced by $\max(1,w)^{2b}$. Matching opposite outputs recovers the witness, and protecting paired arrivals suffices for the rank bound.

The single-exponential bound holds under a witness promise, including few required matches or bounded width. It allows colours to skip invisible splits. The unrestricted search with b = k is exact but has a factorial factor. Single-exponential time for arbitrary four-tree inputs remains open.

[Paper](../../../answers/packages/bordewich2020.11-marked-splits/docs/paper.pdf) · [Proof map](../../../answers/packages/bordewich2020.11-marked-splits/docs/FORMALIZATION.md)
