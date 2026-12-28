# Paper and Lean

The paper uses real-valued depths. `NelpRecognition.Metric` defines the directed graph, paths and compatible full displays. `Vocabulary` defines the signature, selectable option sets and restricted display image. `Inference` describes the incidence relation and Boolean operations. The names in the table belong to `NelpRecognition` in the library and `NelpRecognitionChallenge` in the [comparison interface](../lean/palomar/NelpRecognition/Challenge.lean).

| Paper label | Lean results |
| --- | --- |
| `lem:visible` | `displayed_code`, `exposes`, `prefix_observed`, `option_difference`, `option_observed` |
| `thm:bound` | `path_limit`, `support_limit`, `trim_image`, `bounded_witness` |
| `lem:clauses` | `requirements_iff`, `embedding_table` |
| `thm:projection` | `forget_iff`, `project_iff`, `realizable`, `host_test` |
| `thm:selector` | `recover_correct`, `chosen`, `unique_code`, `essential`, `host_choice` |
| `lem:sample` | `straddling`, `rational_sample` |
| `thm:replace` | `rational_replacement`, `preserve_score` |
| `thm:fit` | `score_budget`, `trimming`, `fitting_budget`, `finite_optimum` |
| `thm:reduction` | `vertex_count`, `spine_has_two_children`, `leaf_has_no_children`, `child_rank_increases`, `parent_none_iff_root`, `children_iff_parent`, `terminal_path_length`, `nelp_iff_subsetWeight_injective`, `not_nelp_iff_subsetCollision`, `collision_iff_equalSubsetSum`, `not_nelp_iff_equalSubsetSum` |
| `prop:range` | `nelp_total_increment_bound` |
| `lem:root` | `root_only_iff` |
| `thm:dp` | `histogram_recurrence`, `cappedCount_correct`, `collision_test_correct`, `pathWeights_complete`, `pathWeights_length_bound` |

## Interpretation

The visible-depth and witness results start with a funnel-free network. The witness cardinality counts arc options. The sharper internal-slot bound in the manuscript counts distinct eligible depths separately for each path. `embedding_table` interprets a restriction of the host through the compatible path family relation. The Boolean proofs establish feasibility and least-word recovery given the host and ordering. The proof that the least feasible host gives a minimum network uses the numbering and witness arguments of the paper.

`rational_replacement` and `preserve_score` compare coordinates that are subset sums. The paper identifies the subsets for a weighted network by following paths and common prefixes. `finite_optimum` assumes a covering pool and an initial fit below the threshold. The universal dictionary argument in the paper verifies those hypotheses. Integer path counting uses a separate endpoint and subset model on the caterpillar and a list recurrence on general directed acyclic graphs.

The [route check](../checks/check_routes.py) compares numbered proof references with direct dependencies across groups. It cannot decide whether a mathematical interpretation is justified. The [scope report](REPORT.md) describes the arguments outside Lean.
