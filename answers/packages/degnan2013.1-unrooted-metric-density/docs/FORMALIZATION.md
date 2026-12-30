# Proof map

The labels refer to the [manuscript](paper.tex). The [proof dependencies](paper_routes.tsv) list the results cited by each proof.

## A reference measure for unrooted coalescent branch lengths

Lean verifies the coordinate inverses, energy decomposition, actual rectangular edge matrix and its Gram determinant, rate scaling, edge offsets, and addition of chart densities on possibly overlapping images. Identifying each chart reference with Hausdorff measure uses the area formula. The rooted coalescent law, route interpretation, legal cell enumeration and implementation are external.

Compare explicit edge rows to the energy, then check both triangular changes of coordinates and their weight product. The density sum requires a single measure whose restrictions are the chart references. The hybrid example checks distinct hazards and overlapping observations.

[Challenge](../lean/palomar/UnrootedDensity/Challenge.lean) · [Solution](../lean/palomar/UnrootedDensity/Solution.lean) · [Comparator](../lean/palomar/UnrootedDensity/comparator.json)

| Paper | Verified declaration |
| :--- | :--- |
| thm:codec | [`UnrootedDensityChallenge.node_leaf_count`](../lean/palomar/UnrootedDensity/Solution.lean#L12) |
| thm:codec | [`UnrootedDensityChallenge.edge_node_count`](../lean/palomar/UnrootedDensity/Solution.lean#L15) |
| thm:codec | [`UnrootedDensityChallenge.unrooted_dimension`](../lean/palomar/UnrootedDensity/Solution.lean#L18) |
| thm:codec | [`UnrootedDensityChallenge.dimension_gap`](../lean/palomar/UnrootedDensity/Solution.lean#L23) |
| thm:codec | [`UnrootedDensityChallenge.decode_encode`](../lean/palomar/UnrootedDensity/Solution.lean#L27) |
| thm:codec | [`UnrootedDensityChallenge.reroot_unroot`](../lean/palomar/UnrootedDensity/Solution.lean#L31) |
| thm:codec | [`UnrootedDensityChallenge.unroot_injective`](../lean/palomar/UnrootedDensity/Solution.lean#L35) |
| thm:codec | [`UnrootedDensityChallenge.correct_unroot`](../lean/palomar/UnrootedDensity/Solution.lean#L39) |
| prop:rateinverse | [`UnrootedDensityChallenge.unaffine_affine`](../lean/palomar/UnrootedDensity/Solution.lean#L45) |
| prop:rateinverse | [`UnrootedDensityChallenge.rate_decode_chart`](../lean/palomar/UnrootedDensity/Solution.lean#L49) |
| prop:rateinverse | [`UnrootedDensityChallenge.rate_chart_injective`](../lean/palomar/UnrootedDensity/Solution.lean#L54) |
| prop:rateinverse | [`UnrootedDensityChallenge.rate_product_pos`](../lean/palomar/UnrootedDensity/Solution.lean#L59) |
| thm:pivots | [`UnrootedDensityChallenge.D_pos`](../lean/palomar/UnrootedDensity/Solution.lean#L63) |
| thm:pivots | [`UnrootedDensityChallenge.E_pos`](../lean/palomar/UnrootedDensity/Solution.lean#L66) |
| thm:pivots | [`UnrootedDensityChallenge.conductance_fork`](../lean/palomar/UnrootedDensity/Solution.lean#L69) |
| thm:pivots | [`UnrootedDensityChallenge.stem_squares`](../lean/palomar/UnrootedDensity/Solution.lean#L74) |
| thm:pivots | [`UnrootedDensityChallenge.free_squares`](../lean/palomar/UnrootedDensity/Solution.lean#L78) |
| thm:pivots | [`UnrootedDensityChallenge.stem_pivot_product`](../lean/palomar/UnrootedDensity/Solution.lean#L84) |
| thm:pivots | [`UnrootedDensityChallenge.free_pivot_product`](../lean/palomar/UnrootedDensity/Solution.lean#L87) |
| thm:pivots | [`UnrootedDensityChallenge.encoded_energy`](../lean/palomar/UnrootedDensity/Solution.lean#L90) |
| thm:pivots | [`UnrootedDensityChallenge.suppressed_energy`](../lean/palomar/UnrootedDensity/Solution.lean#L94) |
| thm:pivots | [`UnrootedDensityChallenge.suppressed_pivot_product`](../lean/palomar/UnrootedDensity/Solution.lean#L101) |
| thm:matrix | [`UnrootedDensityChallenge.jacobian_pos`](../lean/palomar/UnrootedDensity/Solution.lean#L105) |
| thm:matrix | [`UnrootedDensityChallenge.jacobian_sq`](../lean/palomar/UnrootedDensity/Solution.lean#L108) |
| prop:grams | [`UnrootedDensityChallenge.cell_jacobian_pos`](../lean/palomar/UnrootedDensity/Solution.lean#L111) |
| prop:grams | [`UnrootedDensityChallenge.gram_column_scaling`](../lean/palomar/UnrootedDensity/Solution.lean#L115) |
| thm:transfer | [`UnrootedDensityChallenge.map_density_pullback`](../lean/palomar/UnrootedDensity/Solution.lean#L121) |
| thm:transfer | [`UnrootedDensityChallenge.chart_density`](../lean/palomar/UnrootedDensity/Solution.lean#L127) |
| thm:transfer | [`UnrootedDensityChallenge.tree_chart_density`](../lean/palomar/UnrootedDensity/Solution.lean#L136) |
| thm:transfer | [`UnrootedDensityChallenge.finite_chart_sum`](../lean/palomar/UnrootedDensity/Solution.lean#L146) |
| thm:matrix | [`UnrootedDensityChallenge.edge_matrix_energy`](../lean/palomar/UnrootedDensity/Solution.lean#L161) |
| thm:matrix | [`UnrootedDensityChallenge.unrooted_gram_det`](../lean/palomar/UnrootedDensity/Solution.lean#L166) |
| prop:grams | [`UnrootedDensityChallenge.cell_gram_det`](../lean/palomar/UnrootedDensity/Solution.lean#L170) |
| prop:overlay | [`UnrootedDensityChallenge.edge_offsets`](../lean/palomar/UnrootedDensity/Solution.lean#L175) |
| prop:overlay | [`UnrootedDensityChallenge.overlay_density`](../lean/palomar/UnrootedDensity/Solution.lean#L179) |
