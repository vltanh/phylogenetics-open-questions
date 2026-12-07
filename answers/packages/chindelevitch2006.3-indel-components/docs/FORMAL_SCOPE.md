# Formal scope

| Manuscript result | Lean declaration |
| --- | --- |
| Proposition 2, duplicate opening identity across arbitrary blocks | `IndelComponents.cut_identity` |
| Corollary 3, ordinary additivity and zero budget | `IndelComponents.ordinary_additive_iff` |
| Corollary 3, separate modified costs and mixed differences | `IndelComponents.separability` |
| Corollary 3, separability with an empty live frontier | `IndelComponents.empty_frontier_separable` |
| Corollary 3, credit bounds and regret bound for ordinary minimizers | `IndelComponents.discount_bounds`, `IndelComponents.ordinary_minimizer_budget` |
| Theorem 4, dominance for all suffixes, bounded representative count and edge-local scoring | `IndelComponents.frontier_dominance`, `IndelComponents.frontier_size`, `IndelComponents.edge_transition` |
| Proposition 7, boundary and cost identities for repeated copies of a supplied column | `IndelComponents.repeated_column_flags`, `IndelComponents.repeated_column_cost` |

Lean defines the edge-dependent affine cost as a scan with directional flags, using a zero initial flag and zero charges in directions without mismatches. Cut and frontier theorems quantify over arbitrary sets of blocks. The finite representative theorem assumes the given prefix pool lies in the feasible prefix set.

The manuscript supplies the path and trimming arguments, exact flag-domain construction, full tree postorder and traceback, runtime, binary-tree witnesses, and existence of an optimal repeated column. The Python checks exercise these algorithmic and finite parts on synthetic binary alignments.
