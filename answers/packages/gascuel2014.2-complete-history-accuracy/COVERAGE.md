# Formal coverage

In `CompleteHistory`, `Obs T` stores the Boolean leaves and `Ext T` stores the internal states including the root at a fork. `accuracy p k` uses `k+1` observed leaves. The [alignment metadata](lean/palomar/CompleteHistory/formalization.yaml) names the corresponding targets in `CompleteHistoryChallenge`.

| Paper | Declarations | Claim |
|---|---|---|
| Theorem 1 | `fitch_lower`, `fitch_attains`, `pointwise_map`, `complete_history_optimal`, `complete_edges_optimal`, `accuracy_closed_form` | Uniform-root optimum for all states or all edge indicators and the closed form |
| Lemma 2 | `histogram_fold`, `fold_shape_independent`, `scorePolynomial_recurrence` | Weighted binary score counts |
| Theorem 3 | `root_global_gap`, `accuracy_bounds`, `accuracy_log_error` | Finite bounds |
| Corollary 4 | `tree_critical_window`, `tree_consistency_iff`, `tree_vanishing_iff` | Changing shapes and probabilities |
| Theorem 5 | `parent_optimum`, `prior_pointwise`, `prior_sum`, `prior_optimal` | Arbitrary-prior state optimum, with the edge interpretation by `edgeRecord_injective` |
| Theorem 6 | `split_formula`, `gain_strict`, `size_bounds`, `size_separation` | Formula and factors determining extremal sizes |
| Corollary 7 | `prior_bounds`, `prior_error`, `prior_limits` | Error and limit transfer |
| Theorem 8 | `rounding_bounds`, `relative_error` | Error for nonnegative expressions using `Envelope` |

Lean proves optimality for actual binary assignments, uniform-prior randomized and edge bounds, the score enumeration and limiting laws. For arbitrary priors it proves the optimum, split formula, gain criterion, extremal product bounds and uniform error. For heterogeneous transitions Lean proves the error bound for the rounding operations. The pruning interpretation, event kernels, histogram algorithm and bit complexity are manuscript arguments.
