# Formalization map

The paper associates each numbered result with a Lean proof. The corresponding [targets](theorem-map.tsv) belong to `DistanceSplitChallenge`. The [proof references](paper_routes.tsv) are compared with Lean dependencies by `checks/check_routes.py`.

## Meaning of the inputs

The counterexample uses [parent and distance tables](../lean/DistanceSplit/BridgeDefs.lean). Vertex 0 is the root. Leaves 11 through 16 have labels a through f. Each bit combination selects exactly one parent at every hybrid. A vertex path lists children of traversed arcs. The indicator of disagreement between two paths counts the contribution of an edge to their distance. A competing `Forest` may have any finite vertex and state sets, nonnegative masses and arbitrary labelled vertices. The `Bridge` predicate requires only a common endpoint for crossings of the two sides. A rooted realization at a cut edge has this property for all switchings. The interpretation as an average-distance network uses Xu and Ané, Proposition 14.

The generic theorem uses [quartet definitions](../lean/DistanceSplit/Defs.lean) and [polynomial specialization](../lean/DistanceSplit/LocusDefs.lean). `Agreement` equates a four-point orientation with presence in every state. `Regular` gives density and full Lebesgue measure. The finite inference calculus takes seed faces and resolved local witnesses. The paper derives their network meaning, positive middle lengths, the global common-split characterization and the degree-two-blob replacement using the cited graph results.

## Correspondence

| Paper label | Target | Proof module | Content |
| --- | --- | --- | --- |
| `lem:cut` | `cut_bound` | [Bridge](../lean/DistanceSplit/Bridge.lean) | Compatible binary cuts satisfy the separating inequality. |
| `lem:bridge` | `outside` | [Bridge](../lean/DistanceSplit/Bridge.lean) | A root-side path cannot use a vertex on the far side. |
| `lem:bridge` | `inside` | [Bridge](../lean/DistanceSplit/Bridge.lean) | All far-side paths agree on membership of root-side vertices. |
| `lem:bridge` | `switched_cuts` | [Bridge](../lean/DistanceSplit/Bridge.lean) | Every switched edge cut is compatible with the bridge. |
| `thm:bound` | `bridge_bound` | [Bridge](../lean/DistanceSplit/Bridge.lean) | The separating inequality holds for any nonnegative switched-tree law with this bridge. |
| `lem:network` | `choices` | [Witness](../lean/DistanceSplit/Witness.lean) | The state code enumerates independent binary choices bijectively. |
| `lem:network` | `binary` | [Witness](../lean/DistanceSplit/Witness.lean) | Parent choices, vertex degrees and length signs certify the binary network. |
| `lem:network` | `level` | [Witness](../lean/DistanceSplit/Witness.lean) | A cycle cover and the core rank certify a level-three blob with the root as lowest stable ancestor. |
| `lem:network` | `valid` | [Witness](../lean/DistanceSplit/Witness.lean) | The ancestor lists satisfy the parent recurrence with nonnegative masses. |
| `lem:matrix` | `switched_table` | [Witness](../lean/DistanceSplit/Witness.lean) | The weighted distance numerators are eight times the displayed integer table. |
| `lem:matrix` | `distance_table` | [Witness](../lean/DistanceSplit/Witness.lean) | Both length assignments realize the same exact real table. |
| `lem:retained` | `strict_table` | [Witness](../lean/DistanceSplit/Witness.lean) | The quartet inequalities for abcd versus ef are strict. |
| `lem:retained` | `retained` | [Witness](../lean/DistanceSplit/Witness.lean) | The split passes the four-point and compatibility tests. |
| `lem:separate` | `separates` | [Witness](../lean/DistanceSplit/Witness.lean) | The table gives opposite sides 216 and 214. |
| `thm:counter` | `counterexample` | [Witness](../lean/DistanceSplit/Witness.lean) | Neither length assignment admits an equivalent switched-tree law with the bridge. |
| `cor:radius` | `separation_radius` | [Witness](../lean/DistanceSplit/Witness.lean) | Any law with the bridge incurs uniform error at least one eleventh. |
| `lem:table` | `five_taxon_separator_table` | [Main](../lean/DistanceSplit/Main.lean) | The finite color table excludes crossing faces under the inference premises. |
| `lem:table` | `crossing_face` | [Main](../lean/DistanceSplit/Main.lean) | Deleting a taxon transports crossing to the local color table. |
| `thm:closure` | `closure_preserves_separator` | [Main](../lean/DistanceSplit/Main.lean) | Closure preserves the proposed color separator. |
| `lem:mixture` | `mean_pair_formula` | [Main](../lean/DistanceSplit/Main.lean) | Each pair sum is the common base less twice the expected matching middle length. |
| `lem:mixture` | `contribution_positive` | [Main](../lean/DistanceSplit/Main.lean) | A displayed topology has positive weighted middle length. |
| `lem:mixture` | `contribution_zero` | [Main](../lean/DistanceSplit/Main.lean) | An absent topology contributes zero. |
| `lem:mixture` | `one_topology_four_point` | [Main](../lean/DistanceSplit/Main.lean) | One displayed topology gives its strict four-point orientation. |
| `lem:mixture` | `two_topology_unique_max` | [Main](../lean/DistanceSplit/Main.lean) | A missing topology has larger pair sum than either displayed one. |
| `lem:weights` | `switching_weight_positive` | [Main](../lean/DistanceSplit/Main.lean) | All interior switching weights are positive. |
| `lem:weights` | `weight_sum` | [Recovery](../lean/DistanceSplit/Recovery.lean) | The product law has total mass one. |
| `lem:weights` | `switching_weight_boundary` | [Main](../lean/DistanceSplit/Main.lean) | A corner selects exactly one switching. |
| `lem:weights` | `boundary_mean` | [Main](../lean/DistanceSplit/Main.lean) | A mean at a corner is the selected value. |
| `lem:witness` | `pair_poly_evaluation` | [Main](../lean/DistanceSplit/Main.lean) | Pair polynomials evaluate to the finite switching means. |
| `lem:witness` | `difference_at_boundary` | [Main](../lean/DistanceSplit/Main.lean) | At a corner the polynomial difference is the selected state difference. |
| `lem:witness` | `difference_poly_nonzero_witness` | [Main](../lean/DistanceSplit/Main.lean) | A switching matching either index witnesses a nonzero difference. |
| `lem:mixed` | `two_topologies_hit_pair` | [Main](../lean/DistanceSplit/Main.lean) | Two distinct resolutions meet any stated pair of indices. |
| `lem:mixed` | `mixed_difference_nonzero` | [Main](../lean/DistanceSplit/Main.lean) | Each mixed quartet has nonzero pair-difference polynomials. |
| `thm:poly` | `pair_indices_distinct` | [Main](../lean/DistanceSplit/Main.lean) | The product uses distinct indices. |
| `thm:poly` | `pair_indices_complete` | [Main](../lean/DistanceSplit/Main.lean) | Every unordered comparison occurs in the product. |
| `thm:poly` | `exception_polynomial_nonzero` | [Main](../lean/DistanceSplit/Main.lean) | The joint exception polynomial is nonzero. |
| `thm:poly` | `off_exception_pairwise` | [Main](../lean/DistanceSplit/Main.lean) | A nonzero evaluation forces pairwise distinct mixed-quartet sums. |
| `lem:fixed` | `eval_specialize` | [Recovery](../lean/DistanceSplit/Recovery.lean) | Substituting fixed lengths commutes with inheritance evaluation. |
| `lem:fixed` | `fixed_nonzero` | [Recovery](../lean/DistanceSplit/Recovery.lean) | Every admissible length assignment preserves nonvanishing as a polynomial in inheritance. |
| `lem:null` | `radial_finite` | [Null](../lean/DistanceSplit/Null.lean) | A polynomial nonzero at a point has finitely many zeros along each parametrized line from it. |
| `lem:null` | `regular_poly` | [Null](../lean/DistanceSplit/Null.lean) | Nonzero real polynomials are nonvanishing on a dense set of full measure. |
| `thm:generic` | `regular_exception` | [Recovery](../lean/DistanceSplit/Recovery.lean) | Both the joint and every fixed-length exception have null zero sets and dense complements. |
| `lem:pattern` | `distinct_pair_sums_reject_four_point` | [Main](../lean/DistanceSplit/Main.lean) | Pairwise distinct sums exclude every four-point orientation. |
| `lem:pattern` | `resolved_if_common` | [Recovery](../lean/DistanceSplit/Recovery.lean) | A common topology passes its four-point test. |
| `lem:pattern` | `common_if_missing` | [Recovery](../lean/DistanceSplit/Recovery.lean) | An absent topology forces every passing orientation to be common. |
| `thm:agreement` | `pointwise_agreement` | [Recovery](../lean/DistanceSplit/Recovery.lean) | An absent topology gives exact agreement between four-point tests and common orientations. |
| `thm:agreement` | `generic_agreement` | [Recovery](../lean/DistanceSplit/Recovery.lean) | Agreement holds for every quartet off the mixed-quartet exception. |
| `lem:robust` | `pair_sum_error` | [Main](../lean/DistanceSplit/Main.lean) | Two distance errors add to at most twice the budget. |
| `lem:robust` | `stable_pair_equality` | [Main](../lean/DistanceSplit/Main.lean) | Thresholding recovers the exact equality pattern under the margin. |
| `lem:robust` | `stable_pair_order` | [Main](../lean/DistanceSplit/Main.lean) | The same margin preserves strict comparisons. |
