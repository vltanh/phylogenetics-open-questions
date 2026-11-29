import AnomalyScore.Algebra
import AnomalyScore.Graft

/-!
# Centered-square quartet scoring

Public theorem index:
* `centered_square_gap`, `quadratic_characterization`: the exact transform;
* `graft_isTreeMetric`: a literal tree construction, not a feasibility contract;
* `graft_sum_identity`, `optimizer_contains_bridge`: the finite reconstruction result;
* `approximate_optimizer_deficit`, `centered_square_lipschitz`: deterministic robustness;
* `unbiased_integer_identity`, `ordered_pair_count_identity`,
  `independent_pair_kernel`: an unbiased count-based objective.

These are reviewed draft sources; this task deliberately did not compile them.
-/
