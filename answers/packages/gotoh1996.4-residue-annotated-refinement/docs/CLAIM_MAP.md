# Lean claim map

| Manuscript scope | Lean declaration | Hypotheses and conclusion |
| --- | --- | --- |
| Lemma 1, gap opening after profile runs | `AnnotatedWSP.profile_opens_iff`, `AnnotatedWSP.query_opens_iff` | The preceding query-step position, its mode and the last occupied profile position determine the next projected gap opening. |
| Theorem 2, step and run costs | `AnnotatedWSP.profile_run_cost`, `AnnotatedWSP.final_query_step_cost` | The recurrence charges equal direct rational scoring of the projected pair events. |
| Theorem 2, scalar recurrence | `AnnotatedWSP.singleton_update_optimal` | For any fixed profile and query dimensions, a legal path witnesses the optimum computed by the scalar recurrence. |
| Theorem 3, unchanged retained rows | `AnnotatedWSP.wsp_difference_eq_cross` | Suppressing the query row and all-gap columns preserves the retained pair projections. The full score change equals the cross score change. |
| Theorem 3, termination and local optimum | `AnnotatedWSP.fixed_alignments_finite`, `AnnotatedWSP.no_infinite_strict_refinement`, `AnnotatedWSP.stable_sweep_local_optimum` | Fixed input rows define a finite feasible alignment set. Strict score ascent terminates, and exact nonimproving updates for all singleton neighborhoods certify local optimality. |

The scalar recurrence computes its candidate scores individually. The Python code implements joint range updates and predecessor traceback, and the manuscript gives the operation and storage bounds. Alignment accuracy on biological data remains empirical.
