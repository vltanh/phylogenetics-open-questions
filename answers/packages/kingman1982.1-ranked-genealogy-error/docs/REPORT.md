# Formalization and executable checks

A binary history is represented by a successive uniform pair choice at each lineage count and by the coordinate vector of stage durations minus one. The comparison aggregates the histories with a nonbinary event into an atom of the same mass. The binary comparator gives all such histories mass zero. Wright–Fisher stages are represented by the real-valued rates from the parent occupancy formulas.

| Manuscript | Checked declarations in `MergerErrorChallenge` | Scope |
|---|---|---|
| Section 1 | `three_jump` | Three-lineage first-jump ratio and inversion as an identity in the pair and triple probabilities. |
| Theorem 1 | `zero_wait`, `path_domination`, `domination_iff`, `timed_overlap`, `ranked_distance`, `floor_iff`, `zero_binary`, `timed_lower_bound` | Binary history mass on the stage model, ranked and timed distances, attainment of the ranked lower bound and the zero-binary case. |
| Theorem 1 | `affinity_product` | Exact Hellinger affinity in the stage model. |
| Theorem 2 | `wfNo_succ`, `wf_pair`, `wf_sandwich`, `wf_valid`, `wf_exact`, `wf_optimal` | No-collision recurrence, calibration, stage inequalities, finite total variation and optimality in the Wright–Fisher stage model. |

The manuscript supplies the bridge from reproduction laws and continuous holding times to the stage model. `MergerError.OpenGoals` specifies the finite-box truncation bound and the critical and supercritical limits. These results have manuscript proofs. The Cannings convergence theorem is a published result.

The pinned Lake build and transitive axiom audit apply to the Solution. Comparator uses the separate Challenge statements. The Python checker enumerates labelled parent choices at small sizes, verifies stage inequalities and computes binary-history overlaps with exact tail completion. It includes stage laws of zero binary probability, as well as comparisons of the Hellinger product with directly summed geometric terms. [Executable checks](../checks/verify.py)
