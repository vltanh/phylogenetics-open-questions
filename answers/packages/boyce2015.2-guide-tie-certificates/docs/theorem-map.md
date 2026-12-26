# Paper and Lean correspondence

| Paper statement | Literal formal target(s) | Model correspondence |
|---|---|---|
| Lemma 1: update and strict persistence | `average_union_left`, `lower_union_left`, `strict_union_right` | Finite original-data sums divided by actual block cardinalities, positivity proved from nonempty blocks. |
| Lemma 2: strict diamond | `same_or_disjoint`, `strict_diamond` | Concrete finite partitions and arithmetic means. No commutation/confluence hypothesis is assumed. |
| Lemma 3: completion, atomicity, collision | `exists_run`, `output_atomic`, `output_not_root`, `collision_counterrun` | Explicit lists of legal global-minimum merges. Incompatible clade survives every completion. |
| Lemma 4: stripping | `strip_run` | The residual run remains strict. Outputs agree after inserting the stripped clade. |
| Theorem 5: exact one-run audit | `audit_iff_unique`, `strict_run_unique` | Exactly the same selected trace occurs in the audit and in the output being compared with all other complete traces. |
| Corollary 6: complete witness | `failed_audit_witness` | Existence of another complete run with a different clade set. The executable constructive branch is checked independently. |
| Proposition 7: emergent tie metric | `emergent_distances_distinct`, `emergent_metric_basics`, `emergent_strict_triangles`, `emergent_guides` | Literal four-by-four rational values and two complete three-merge runs. |
| Proposition 8: distance-only classifier obstruction | `Witnesses.mem_paths_iff`, `uniqueBest_spec`, `checked_output`, `all_cases_checked`, `exact_candidate_scores`, `literal_path_counts`, `distinct_sequences`, `output_difference`, `checked_each`, `stable_and_unstable`, `same_distance_data`, `no_distance_only_separator`, `no_distance_only_stability_classifier` | Complete monotone paths, uniform cross-profile symbol scores and exactly the three stated canonical first-pair guides. All maximizing paths are quantified, not just the displayed candidates. |
| Theorem 9, final alignment criterion | `project_twice`, `align_trace`, `recover_profile`, `alignment_iff_local` | Ordered minimum choices, supported initial profiles and a total rule preserving restriction to both child blocks. |
| Corollary 10, different guides and alignments | `guide_and_alignment` | A pair must differ in both clade set and final labelled output. |

The generic profiles use residue indices. The concrete witnesses of Proposition 8 use letters and gaps. The executable enumerates reachable partitions for a symmetric scoring rule.

Lean proves the guide criterion, the finite alignment obstruction, recovery of profiles by row restriction, the equivalence for all reachable ordered minima and the criterion for unequal alignments on distinct hierarchies. The search over partitions, optimal-path dynamic program and resource bounds are implementation arguments.
