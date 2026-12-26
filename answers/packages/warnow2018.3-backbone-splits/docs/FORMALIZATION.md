# Split constraints and viable clusters

[Paper](paper.pdf) · [Definitions](../lean/BackboneSplits/Defs.lean) · [Theorems](../lean/BackboneSplits/Main.lean) · [Comparator targets](../lean/palomar/BackboneSplits/Challenge.lean)

A binary tree is a maximal laminar family of sides oriented away from a fixed leaf. The family contains the trivial splits. A graft on a backbone edge is witnessed by two lifts with the same **nonempty** backbone trace and opposite membership of the new taxon. A pair of outside singletons has empty traces and cannot identify such an edge.

| Result | Main declarations | Interpretation |
|---|---|---|
| Theorem 1 | `candidates_eq_union`, `candidates_exact`, `enumeration_exact`, `output_count`, `output_bounds`, `width_bound` | The powerset specification equals the local construction. The exact count allows disconnected placement sets. Connectedness makes containment sufficient. |
| Proposition 2 | `simultaneous_hull`, `feasible_inside_hull`, `disconnected_obstruction` | Independent hull choices occur together. An ordinary split pool cannot exclude an interior gap. |
| Lemma 3 | `projection_connected`, `placement_intersection` | Projecting onto a smaller leaf set permits a different anchor. Edge tests preserve connectedness, allowing the empty set. |
| Proposition 4 | `fixed_edge_lower` | Pinning every outside leaf to one edge forces every subset lift. The paper realizes the placements with incomplete quartet observations. |
| Theorem 5 | `dominates`, `padded_coverage`, `padded_optimal` | Auxiliary sources cover missing quartets. Multiplicity preserves the original optimum under restriction. |
| Theorem 6 | `restriction_binary`, `screened_exact`, `dynamic_feasible`, `pruning_exact`, `marking_exact`, `screened_union` | Filtering enforces entire source trees. A split occurs in a feasible tree exactly when reachable by productive decompositions from the root. |
| Corollary 7 | `profile_connected`, `profile_union`, `profile_bound`, `omissions_bound` | Any hard source can act as backbone. The exact union satisfies both the local overlap and the omission bounds. |

In [Dynamic.lean](../lean/BackboneSplits/Dynamic.lean), `marked_fill` extends any witness for a marked cluster by adjoining a productive sibling at each ancestor. The converse descends from the root of an arbitrary feasible tree. The rule in [SourceDefs.lean](../lean/BackboneSplits/SourceDefs.lean) permits either child to occur first. The paper analyzes the size-ordered implementation with a trie. The [graph checks](../checks/verify.py) compare marking, per-split pruning and direct enumeration of trees.

The graph interpretation, running times, input reductions, RF barrier and cited hardness and optimization results are manuscript arguments. The kernel statements concern finite split families, the feasibility and marking rules and the quartet padding argument. The [Solution](../lean/palomar/BackboneSplits/Solution.lean) uses the library. Only the separate Challenge has statement placeholders.

From the package root run `python3 checks/package.py --check` for the manifest and archive. Run `lake build` inside `lean/`, then `python3 ../checks/comparator.py` there to audit the declarations and compare fresh local exports with the Lean, NanoDa and verified con-ron kernels.
