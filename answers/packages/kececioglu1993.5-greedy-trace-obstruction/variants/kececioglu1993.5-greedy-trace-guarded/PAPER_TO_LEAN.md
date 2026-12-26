# Exact paper-to-Lean correspondence

All declarations below are in `lean/GreedyTrace/Main.lean`, namespace
`GreedyTrace`. The definitions of ordinary alignments and greedy runs are in
`Defs.lean`; the independent Challenge copies that entire file before stating
its targets. No theorem assumes that a run takes the proposed schedule.

| Paper | Definitions / declarations | Scope |
|---|---|---|
| Literal alignment model and equation (1) | `Alignment`, `localScore`, `score` | Every row has strictly increasing natural-number columns. Values beyond the finite row length are unused. |
| Lemma 1 | `localScore_le_two`, `local_zero_of_anchors`, `local_zero_of_first_bridge` | The local disjointness and all anchor cases used by the proof. |
| Theorem 2 | `score_bound`, `good_score`, `bad_score`, `exact_optimum` | `IsGreatest` over the scores of all ordinary alignments, with explicit attainment. |
| Literal greedy rule | `selected`, `edgeLoss`, `edgeGain`, `loss`, `gain`, `Legal`, `advance`, `GreedyStep`, `GreedyRun` | Edges are counted as cut or retained when the first endpoint is emitted. |
| Lemma 3 | `greedy_before`, `greedy_corner`, `greedy_middle`, `greedy_tail`; `before_gain`, `corner_gain`, `middle_gain`, `tail_gain` | Equivalences characterize every legal minimum-loss choice at all reachable states. |
| Theorem 4 | `every_greedy_run`, `exists_greedy_run` | Arbitrary complete runs score 8 and a complete run exists for every n. |
| Corollary 5 | `no_constant_factor`, `no_real_factor` | Explicit integer witness n=4K; arbitrary real factors via the Archimedean property. |

## Deliberate boundaries

The source-supercomponent implementation and the rejected unguarded family are
independently audited in Python and discussed as source-fidelity analysis.
They are not represented as a separate kernel-verified theorem. The displayed
guard edges make frontier connectivity immediate in the mathematical family;
the Lean algorithm is the explicitly defined minimum-immediate-loss rule.

No result for the original pairwise-alignment-graph promise is asserted. No
complexity lower bound, kernel acceptance, or novelty verification is asserted.
