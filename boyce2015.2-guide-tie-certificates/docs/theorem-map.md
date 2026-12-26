# Paper–Lean correspondence

Status: complete proof source, reviewed without compilation. The paper makes no kernel-verification claim.

| Paper statement | Literal formal target(s) | Model correspondence |
|---|---|---|
| Lemma 1: update and strict persistence | `average_union_left`; `lower_union_left`; `strict_union_right` | Finite original-data sums divided by actual block cardinalities; positivity proved from nonempty blocks. |
| Lemma 2: strict diamond | `same_or_disjoint`; `strict_diamond` | Concrete finite partitions and arithmetic means. No commutation/confluence hypothesis is assumed. |
| Lemma 3: completion, atomicity, collision | `exists_run`; `output_atomic`; `output_not_root`; `collision_counterrun` | Explicit lists of legal global-minimum merges. Incompatible clade survives every completion. |
| Lemma 4: stripping | `strip_run` | The residual run remains strict; outputs agree after inserting the stripped clade. |
| Theorem 5: exact one-run audit | `audit_iff_unique` | Exactly the same selected trace occurs in the audit and in the output being compared with all other complete traces. |
| Corollary 6: complete witness | `failed_audit_witness` | Existence of another complete run with a different clade set. The executable constructive branch is checked independently. |
| Proposition 7: emergent tie metric | `emergent_distances_distinct`; `emergent_metric_basics`; `emergent_strict_triangles`; `emergent_guides` | Literal four-by-four rational values and two complete three-merge runs. |
| Proposition 8: distance-only classifier obstruction | `Witnesses.mem_paths_iff`; `uniqueBest_spec`; `checked_output`; `all_cases_checked`; `exact_candidate_scores`; `literal_path_counts`; `distinct_sequences`; `output_difference`; `stable_and_unstable`; `same_distance_data`; `no_distance_only_stability_classifier` | Complete monotone paths, uniform cross-profile symbol scores and exactly the three stated canonical first-pair guides. All maximizing paths are quantified, not just the displayed candidates. |

Supporting partition lemmas prove validity preservation, the cardinality decrease and raw merge-expression commutation. The `strict_run_unique` theorem is the forward direction of Theorem 5.

## Computational illustrations and implementation

The heap implementation, machine-operation bounds, and Python reference refinement are not formalized. The guide certificates are replayed directly from original-data means.

The finite profile illustration has a separate exhaustive path checker (`checks/profile_witness.py`), which enumerates all literal legal monotone paths and reports a unique optimum at every one of twelve merges. The corresponding independent finite certificates and semantic bridge are in `GuideTies/Witnesses.lean`. They use ordinary `decide`, not native-code certificates, and are source-reviewed but uncompiled. They are not used to prove Theorem 5.
