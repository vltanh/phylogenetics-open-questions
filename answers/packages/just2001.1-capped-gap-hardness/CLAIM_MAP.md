# Scope of the Lean proofs

| Mathematical step | Lean coverage |
| --- | --- |
| Pair projection and run lengths | `remove_double_gap` gives the deletion rule. `projected_runs_positive` verifies the run lengths. `same_shift_runs`, `left_then_right_runs` and `right_then_left_runs` give the projected benchmark patterns. |
| Tariff transfer | `pair_cost_dominates` and `sp_cost_dominates` establish dominance over charge two. `unit_runs_preserve_cost` and `unit_benchmark_preserves_sp_cost` give equality on unit-run benchmarks. `benchmark_approximation_transfer` gives the comparison with the unchanged benchmark. |
| Decoder bound | `cross_class_identity` and `cross_class_gap_lower` verify the class-size calculation. `decoder_score_lower` combines the gap bound, the static-edge charges and the incident-edge estimate. `decoded_cut_approximation` verifies the quantitative loss bound. |
| Complexity results | The manuscript constructs the cubic-graph words, establishes the support and edge-count hypotheses used by the decoder, and proves the complexity consequences. The executable checks those hypotheses on synthetic graph words. |
