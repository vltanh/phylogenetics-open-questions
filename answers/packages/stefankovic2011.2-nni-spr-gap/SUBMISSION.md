# Palomar draft package

Extract `submission.zip` into an independent directory. The project in `lean/` pins the toolchain, mathlib, and transitive dependencies. Challenge and Solution share the same statement interfaces. All thirteen proofs are unfinished. Lean and Comparator were deferred.

| Declaration in `NNISPRGapChallenge` | Manuscript correspondence |
| --- | --- |
| `five_leaf_trap` | Section 2, unique mode, strict trap and one SPR exit |
| `five_leaf_two_step_descent` | Lemma 2, two strictly decreasing leaf-SPR moves suffice |
| `strictly_repaired_split` | Proposition 3, weighted score falls when a split is repaired |
| `expanded_scores_order` | Section 4, likelihood ordering from the leading score and uniform residual |
| `jc_mixture_short_edge_expansion` | Lemma 4, fixed-rate JC mixture expansion over optimized JC trees |
| `log_weight_order` | Lemma 5, exponential weight ordering given empirical log-weight control |
| `stationary_local_escape_bound` | Theorem 1 proof, stationary flow bound for a local trap |
| `singleton_trap_distance` | Theorem 1 proof, total variation lower bound from a singleton trap |
| `improving_block_draw` | Theorem 1 proof, high probability of improving on an available SPR block |
| `increasing_block_draw` | Theorem 1 proof, small probability of increasing score on any SPR block |
| `one_step_integer_drift` | Theorem 1 proof, one-step drift for a bounded integer score |
| `stopped_drift_tail` | Theorem 1 proof, bound on the tail of the mode hitting time |
| `hit_and_stay_total_variation` | Theorem 1 proof, mixing bound from hitting the mode and remaining there |

The JC expansion uses a finite unrooted binary tree with explicit node and edge incidences. The draft separates the five-leaf certificate, weighted monotonicity, expansion, empirical ordering, and finite-chain estimates. The geometric pendant-clade lift, empirical concentration and prior integration, assembly of the full theorem, and the separate pure-data census are in the manuscript and checks.

[Lean toolchain](lean/lean-toolchain) · [Lake manifest](lean/lake-manifest.json) · [Comparator](lean/palomar/NNISPRGap/comparator.json) · [Palomar metadata](lean/palomar/NNISPRGap/formalization.yaml)
