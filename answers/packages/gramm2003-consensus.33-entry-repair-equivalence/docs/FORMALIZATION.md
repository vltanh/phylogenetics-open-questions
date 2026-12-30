# Lean representation and proof map

The [manuscript](paper.tex) and the [theorem map](theorem-map.tsv) identify each statement by a TeX label. A label may cover several declarations, for example the directions of a witness transformation and the resulting budget equivalence. The [target map](../checks/target-map.json) specifies the declaration names and binders for generating [Challenge](../lean/palomar/EntryRepair/Challenge.lean) and [Solution](../lean/palomar/EntryRepair/Solution.lean).

## Witnesses and costs

[Defs](../lean/EntryRepair/Defs.lean) represents the matrix by `R → C → Option A`. The default for filling an unconstrained group and locus is supplied explicitly in the partition criterion. A row assignment has codomain `P`. No surjectivity or complementary allele constraint is imposed. `Fits` quantifies over all observations even when a finite cost list charges only some of them. The ordinary objective enumerates each cell once.

[Equivalence](../lean/EntryRepair/Equivalence.lean) uses `repair` to fill the observed support from a fitting witness and `changeMask` to erase differences. Equal support is essential to the reverse cost equality. Equality of feasible budgets implies equality of the optima whenever finite.

## Deletions

[Graph](../lean/EntryRepair/Graph.lean) proves the partition criterion and the coloring and induced edge identities. `GraphAdj` keeps a fixed vertex type. A missing cell has no neighbors, and erasure removes precisely the edges incident to selected cells. Isolated vertices may receive either color.

[DeletionDefs](../lean/EntryRepair/DeletionDefs.lean) encodes protected and deletable vertices by the summands of `Sum U V`. `Protected` counts the selected elements of an enumeration of `V`. Its use in [Protected](../lean/EntryRepair/Protected.lean) requires coverage and no duplicates. `OCT` permits any deletion list of length at most the budget. Repeated vertices cannot help. The proof finds an unused copy index and restricts a coloring to that layer.

[Removals](../lean/EntryRepair/Removals.lean) gives the graph equivalences for individual deletion masks and for budgets. `RowAdj` has no protected vertices. `ColumnAdj` protects a pair of opposite colors for each row and connects only mixed loci. `actual_cost` counts the selected observed cells. This permits dropping selected missing cells before passing to a deletion list.

## Padding

[PaddingDefs](../lean/EntryRepair/PaddingDefs.lean) represents ordered columns by natural numbers. A finite matrix extends by missing values beyond its last column. Block positions `(c,t)` have index `3*c+t` with `t : Fin 3`. [Padding](../lean/EntryRepair/Padding.lean) proves the support formula for nonempty interval rows. The separate budget equivalence needs neither interval support nor a canonical starting index. It charges a list of blocks corresponding to the original finite coordinate list.

## Verification boundary

The [audit](../lean/scripts/Audit.lean) checks library and Solution dependencies, then exports the dependencies between mapped declarations. The [route checker](../checks/check_routes.py) compares these dependencies by label with the [proof references](paper_routes.tsv). The [local instructions](../SUBMISSION.md) include the kernel and archive checks. Published complexity theorems, size bounds and Python implementations lie outside the Lean proof.
