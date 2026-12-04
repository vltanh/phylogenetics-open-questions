# Palomar draft package

Extract `submission.zip` into an independent directory. The pinned Lean project is in `lean/`. Challenge and Solution import the same definitions and have identical statement interfaces. All twelve Solution proof bodies remain unfinished. Lean elaboration and Comparator were deferred.

| Declaration in `ConditionalLocarnaChallenge` | Manuscript correspondence |
| --- | --- |
| `arc_perturbation` | Theorem 1 single retained-arc estimate |
| `optimal_score_perturbation` | Theorem 1 maximization step |
| `clipped_distance_perturbation` | Theorem 2 dissimilarity estimate with a bounded quantile change |
| `update_distance_perturbation` | Theorem 2 WPGMA update invariant |
| `margin_preserves_merge` | Theorem 2 competing merge gap |
| `clipped_zero_pattern` | Proposition 3 stable clipped ties |
| `profile_is_uniform` | Proposition 4 conditional null on a type class |
| `conservative_rank_count` | Finite uniform-index rank bound in Section 3 and Theorem 5 |
| `selected_cluster_rank` | Theorem 5 domination by the whole-hierarchy maximum |
| `independent_edge_replay_understates_max` | Section 4 symbolic three-word comparison |
| `first_true_holm_threshold` | Theorem 6 first true rejection threshold |
| `confirmed_paths_stay_within_classes` | Theorem 6 graph purity step |

The draft represents the WPGMA argument by local updates and a merge margin, with induction over the selected merge path in the manuscript. The conditional probability assertions use finite counts and probabilities over exact profile classes. The replay proof uses exchangeability of the full scorer and clustering outputs as described in the manuscript. The global rank and Holm statements encode the finite counting and threshold steps instead of the entire resampling pipeline.

[Lean toolchain](lean/lean-toolchain) · [Lake manifest](lean/lake-manifest.json) · [Comparator](lean/palomar/ConditionalLocarna/comparator.json) · [Palomar metadata](lean/palomar/ConditionalLocarna/formalization.yaml)
