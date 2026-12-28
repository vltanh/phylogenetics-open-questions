# Choosing projections for fixed-tree alignment

`altschul1989-stars.5` · [Altschul and Lipman, §9, p. 207](https://doi.org/10.1137/0149012) · [Question](../../../questions/altschul1989-stars.5.json)

For a leaf subset, retain its spanning subtree including all unknown ancestral rows. At each grid cell, store the cheapest complete path through it if that cost is within a chosen cap. The [draft](../../../answers/packages/altschul1989-stars.5-tree-projections/docs/paper.pdf) shows how to use smaller tables to discard cells safely. A dynamic program chooses subtrees under a budget by tracking how often each evolutionary edge is used.

## When a triple matters

On a weighted star, distinct letters on the heaviest spokes force all rows to move together at the optimum. Pair bounds admit a region of full dimension. The heavy triple alone isolates the diagonal on its leaves, so each extension can start from that short list. On identical strings the pair tables already restrict the final grid to the diagonal, and recursion costs extra. The comparison measures grid work for the complete region under a cap. The expense of selecting tables can depend strongly on the degree of the tree.

[Proofs and experiments](../../../answers/packages/altschul1989-stars.5-tree-projections/README.md) · [Published sum-of-pairs results](../../../answers/packages/altschul1989-stars.5-recursive-projections/README.md) · [Scope](../../../relationships/altschul1989-stars.5--answer--altschul1989-stars.5-tree-projections.json)
