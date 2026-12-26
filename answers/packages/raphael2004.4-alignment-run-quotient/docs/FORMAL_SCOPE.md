# Draft Lean scope

| Draft declaration | Manuscript claim |
| --- | --- |
| `run_maps_whole_tiles` | Section 2, closed cuts send entire tiles to entire tiles |
| `signed_component_quotient` | Theorem 1, residue component labels |
| `mirrored_component_count` | Theorem 1, cardinality under reflection |
| `quotient_occurrence_labels` | Proposition 2, occurrence-labelled edge preservation |
| `full_span_shifts` | Proposition 3, periodic residue classes |
| `count_after_singleton_pair` | Proposition 4, orbit membership from a count |
| `collapsed_prefix_detects_hit` | Proposition 4, query for the canonical representative |
| `marked_orbit_weight` | Proposition 4, marked prefix count |
| `rank_select_recovers_occurrences` | Proposition 4, enumerate occurrences by rank |

The signed graph statements assume a valid frame, which records the
spanning-tree orientations and inconsistent-cycle flags. The finite
oracle reductions state the count and rank identities used with the
published interval-pairing algorithms. Their complexity proofs, the
cut queue, packed array implementation and graph stream time are
presented in the manuscript. The packed and tiled code can be tested
without Lean. Each theorem has an explicit proof hole. Lean
compilation and Comparator evaluation were deferred.
