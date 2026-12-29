# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/SparseSeptet/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/SparseSeptet/Challenge.lean) imports definitions and the [Solution](../lean/palomar/SparseSeptet/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `lem:zero` | [Main](../lean/SparseSeptet/Main.lean) | `all_sextet_supports_six` |
| `lem:zero` | [Main](../lean/SparseSeptet/Main.lean) | `row_keys_valid` |
| `lem:zero` | [Main](../lean/SparseSeptet/Main.lean) | `star_keys_valid` |
| `lem:zero` | [Main](../lean/SparseSeptet/Main.lean) | `map_key_support` |
| `lem:zero` | [Main](../lean/SparseSeptet/Main.lean) | `mapped_support_six` |
| `lem:zero` | [Main](../lean/SparseSeptet/Main.lean) | `mapped_support_subset` |
| `lem:zero` | [Main](../lean/SparseSeptet/Main.lean) | `cycle_zero` |
| `lem:zero` | [Main](../lean/SparseSeptet/Main.lean) | `zero_table` |
| `lem:candidate` | [Main](../lean/SparseSeptet/Main.lean) | `candidate_iff` |
| `thm:algorithm` | [Main](../lean/SparseSeptet/Main.lean) | `sparse_omission_exact` |
| `thm:algorithm` | [Main](../lean/SparseSeptet/Main.lean) | `unique_owner` |
| `thm:algorithm` | [Main](../lean/SparseSeptet/Main.lean) | `unique_extension` |
| `thm:algorithm` | [Main](../lean/SparseSeptet/Main.lean) | `candidate_visits_exact` |
| `thm:algorithm` | [Main](../lean/SparseSeptet/Main.lean) | `candidate_count_bound` |
| `thm:algorithm` | [Main](../lean/SparseSeptet/Main.lean) | `evaluation_budget` |
| `thm:algorithm` | [Main](../lean/SparseSeptet/Main.lean) | `total_probe_budget` |
| `thm:algorithm` | [Main](../lean/SparseSeptet/Main.lean) | `owner_probes_per_support` |
| `prop:dense` | [Main](../lean/SparseSeptet/Main.lean) | `constant_table` |
| `prop:dense` | [Main](../lean/SparseSeptet/Main.lean) | `septets_per_support` |
| `prop:dense` | [Main](../lean/SparseSeptet/Main.lean) | `dense_output_count` |
| `prop:dense` | [Seeds](../lean/SparseSeptet/Seeds.lean) | `dense_alignment` |
| `prop:star` | [Main](../lean/SparseSeptet/Main.lean) | `cycle_star` |
| `prop:star` | [Main](../lean/SparseSeptet/Main.lean) | `star_formula` |
| `prop:star` | [Main](../lean/SparseSeptet/Main.lean) | `star_positive_iff` |
| `prop:dna` | [Main](../lean/SparseSeptet/Main.lean) | `dna_star_bridge` |
| `prop:dna` | [Main](../lean/SparseSeptet/Main.lean) | `dna_counterexample` |
| `prop:dna` | [Main](../lean/SparseSeptet/Main.lean) | `dna_zero_initial_sextets` |
| `thm:decoder` | [Full](../lean/SparseSeptet/Full.lean) | `finite_min_mem` |
| `thm:decoder` | [Full](../lean/SparseSeptet/Full.lean) | `finite_min_le` |
| `thm:decoder` | [Full](../lean/SparseSeptet/Full.lean) | `right_minimum_le` |
| `thm:decoder` | [Full](../lean/SparseSeptet/Full.lean) | `right_minimum_witness` |
| `thm:decoder` | [Full](../lean/SparseSeptet/Full.lean) | `right_minimum_nonnegative` |
| `thm:decoder` | [Full](../lean/SparseSeptet/Full.lean) | `extension_gap_nonnegative` |
| `thm:decoder` | [Full](../lean/SparseSeptet/Full.lean) | `gap_mem_full` |
| `thm:decoder` | [Full](../lean/SparseSeptet/Full.lean) | `positive_full_gap` |
| `thm:decoder` | [Full](../lean/SparseSeptet/Full.lean) | `positive_certificate_weight` |
| `thm:decoder` | [Full](../lean/SparseSeptet/Full.lean) | `full_split_decoder` |
| `thm:fullcount` | [Full](../lean/SparseSeptet/Full.lean) | `mem_full_certificates` |
| `thm:fullcount` | [Full](../lean/SparseSeptet/Full.lean) | `full_certificate_exists` |
| `thm:fullcount` | [Full](../lean/SparseSeptet/Full.lean) | `full_certificate_count` |
| `thm:fullcount` | [Full](../lean/SparseSeptet/Full.lean) | `positive_balanced_covered` |
| `thm:fullcount` | [Full](../lean/SparseSeptet/Full.lean) | `positive_full_count_sparse` |
| `thm:fullcount` | [Full](../lean/SparseSeptet/Full.lean) | `positive_full_count` |
| `thm:fullcount` | [Full](../lean/SparseSeptet/Full.lean) | `positive_certificate_count` |
| `thm:fullcount` | [Full](../lean/SparseSeptet/Full.lean) | `full_decode_probe_budget` |
| `thm:fullcount` | [Full](../lean/SparseSeptet/Full.lean) | `full_verification_probe_budget` |
| `thm:seeds` | [Seeds](../lean/SparseSeptet/Seeds.lean) | `seed_coverage` |
| `thm:seeds` | [Seeds](../lean/SparseSeptet/Seeds.lean) | `seed_count` |
| `thm:seeds` | [Seeds](../lean/SparseSeptet/Seeds.lean) | `improved_count` |
| `lem:children` | [Restriction](../lean/SparseSeptet/Restriction.lean) | `children_cover` |
| `lem:children` | [Restriction](../lean/SparseSeptet/Restriction.lean) | `drop_card` |
| `lem:children` | [Restriction](../lean/SparseSeptet/Restriction.lean) | `unique_parent` |
| `lem:combine` | [Restriction](../lean/SparseSeptet/Restriction.lean) | `restricted_gaps` |
| `lem:combine` | [Restriction](../lean/SparseSeptet/Restriction.lean) | `combine_exact` |
| `lem:combine` | [Restriction](../lean/SparseSeptet/Restriction.lean) | `nonnegative_gaps` |
| `thm:reconstruction` | [Restriction](../lean/SparseSeptet/Restriction.lean) | `local_query` |
| `thm:reconstruction` | [Reconstruct](../lean/SparseSeptet/Reconstruct.lean) | `reconstruction` |
| `thm:cost` | [Levels](../lean/SparseSeptet/Levels.lean) | `block_count` |
| `thm:cost` | [Levels](../lean/SparseSeptet/Levels.lean) | `level_bound` |
| `thm:cost` | [Levels](../lean/SparseSeptet/Levels.lean) | `work_space` |

Lean proves locality, ownership, probe counts, the dense column construction, the DNA obstruction, the full-split decoder, the seed bounds, child coverage, the restriction minimum, induction on a decreasing schedule and the geometric work and cache sums. The manuscript connects the nested formulas to the flattened gaps and accounts for the dyadic schedule, arrays, tries, alignment scans and smaller sides. The Python implementation and the C++ comparison are checked separately.
