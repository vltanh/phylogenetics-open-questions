# Palomar proof package

Extract `submission.zip` into an independent directory. The pinned Lean project is in `lean/`. Challenge and Solution share the statement interfaces below. The Solution imports the proof implementations.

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
| `order_statistic_perturbation` | Theorem 2 quantile estimate |
| `selected_cluster_rank_count` | Theorem 5 finite count across selected hierarchies |

The WPGMA formalization covers the quantile, local updates and merge margin. The conditional probability statements cover finite profile-class normalization and rank counts. The manuscript supplies the full merge induction, exchangeability of the replayed hierarchies and the probability union bound for Holm.

[Lean toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) and [Comparator](lean/palomar/ConditionalLocarna/comparator.json) and [Palomar metadata](lean/palomar/ConditionalLocarna/formalization.yaml)

Check the repository archive with `python -B checks/build_submission.py --check`. From the extracted package, run:

```sh
python -B checks/verify.py
python -B checks/independent.py | diff - checks/independent-results.json
cd lean
lake build
lake env lean Audit.lean
lake env lake comparator --config=palomar/ConditionalLocarna/comparator.json
```
