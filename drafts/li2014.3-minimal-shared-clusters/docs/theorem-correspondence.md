# Paper ↔ Lean correspondence

All targets are source-reviewed and uncompiled. The Challenge imports only theorem-free `Defs` and `RunDefs`. The full proofs are in `lean/SharedClusters/`; the Solution imports that library.

| Paper result | Independent Palomar target |
|---|---|
| Theorem 1: complete local family | `SharedClustersChallenge.complete_local_family` |
| Theorem 2: all inclusion-minimal local choices | `SharedClustersChallenge.minimal_local_choices` |
| Theorem 2: weighted local decision equivalence | `SharedClustersChallenge.local_weighted_budget` |
| Sections 1–2: actual child unions equal partial-map selection | `SharedClustersChallenge.literal_child_map_bridge` |
| Corollary 3: exact weighted decision search | `SharedClustersChallenge.global_weighted_budget` |
| Corollary 3: candidate optimum equals true optimum | `SharedClustersChallenge.candidate_optimum_equivalence` |
| Corollary 3: nonvacuous minimum certificate | `SharedClustersChallenge.minimum_exists_in_pool` |
| Lemma 4: literal tree compatibility bridge | `SharedClustersChallenge.shared_clusters_are_soft` |
| Theorem 5: actual well-formed quotient tree exists | `SharedClustersChallenge.quotient_tree_exists` |
| Theorem 5: literal quotient sibling unions equal legal block choices | `SharedClustersChallenge.literal_quotient_shared_iff` |
| Section 3: exact partition invariant | `SharedClustersChallenge.merge_preserves_partition` |
| Section 3: concrete termination rank | `SharedClustersChallenge.merge_rank_decreases` |
| Lemma 6: intersecting minimal choices are pairs | `SharedClustersChallenge.minimal_overlap_pairs` |
| Lemma 6: derived literal contraction diamond | `SharedClustersChallenge.concrete_minimal_diamond` |
| Theorem 7: terminal minimal run exists | `SharedClustersChallenge.minimal_run_exists` |
| Theorem 7: equal terminal lengths | `SharedClustersChallenge.minimal_run_length_unique` |
| Lemma 8: positive refinement to identical endpoint | `SharedClustersChallenge.legal_move_refines` |
| Theorem 9: every minimal run is unrestricted longest | `SharedClustersChallenge.minimal_run_is_longest` |
| Theorem 9: minimum-cardinality runs exist | `SharedClustersChallenge.minimum_card_run_exists` |
| Theorem 9: arbitrary minimum-cardinality tie choices are longest | `SharedClustersChallenge.minimum_card_run_is_longest` |
| Corollary 10: nonnegative weighted optima with cardinality ties | `SharedClustersChallenge.weighted_cardinality_tie_is_minimal` |
| Section 3: singleton taxa give the initial valid state | `SharedClustersChallenge.initial_partition` |
| Theorem 7: termination is the final residual state | `SharedClustersChallenge.terminal_iff_small` |
| Theorem 2: two cheapest singleton atoms suffice | `SharedClustersChallenge.two_minima_pair_weight` |

The complete proof library additionally includes the stronger source-level bridge `quotient_minimum_supplies_move`, which turns the actual candidate search on the constructed collapsed trees into a globally minimum-cardinality block move. The quotient tree is constructed and proved well formed; it is not supplied as an oracle.

## Exact boundaries

- The theorem family is finite and universal over the defined tree and partition models. No bounded-instance checker is used as a proof of an infinite claim.
- Component safety accounts for leaves outside either parent subtree.
- Local candidates need not be globally inclusion-minimal; the global minimum proof uses a contained candidate for each feasible set.
- Nonnegative integer weights are supported. Arbitrary zero-cost optima need not be inclusion-minimal; the weighted tie theorem explicitly includes a cardinality tie rule.
- All sequence statements use current-block cardinality and count the final residual pair.
- The arbitrary-hard-clade structural theorem applies to any number of trees. The O(n³)/O(n⁴) bounds are for two trees and are paper-level arithmetic-operation analyses.
- The canonical quotient hierarchy is built from nonempty projected original clades plus singleton current blocks. The exact sibling-union bridge is proved for that concrete construction.
- Lean compilation, kernel verification, executed axiom audit, Comparator/NanoDa replay, and external submission were not run.
