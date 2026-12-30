# Smallest generators of full LCA orders in phylogenetic networks

For full LCA orders of rooted phylogenetic networks, deciding whether a classical closure generator of size at most a given threshold exists is NP-complete. Minimization is APX-complete on the circuit family of height-two networks, with a $4/3$ approximation from the order alone. For a tree on $n\ge3$ leaves with $c$ two-leaf clusters, the minimum is $\binom n2-c$.

The reduction gives exact cost $4m+\tau$ for a cubic graph on $m$ vertices with cover number $\tau$. Its full orders include pairs without unique LCAs. The complexity when every pair has a unique LCA remains open. Lean proves the graph construction, closure equivalence, cardinalities and approximation guarantees. The complexity deductions and run times are in the manuscript.

[Paper](../../../answers/packages/lindeberg2026.10-full-tree-closure/docs/paper.pdf) · [Proof map](../../../answers/packages/lindeberg2026.10-full-tree-closure/docs/FORMALIZATION.md)
