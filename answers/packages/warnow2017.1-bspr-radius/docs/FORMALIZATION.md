# Statement and proof correspondence

The [library](../lean/BSPRRadius/Main.lean) supplies the [Solution](../lean/palomar/BSPRRadius/Solution.lean). The [Challenge](../lean/palomar/BSPRRadius/Challenge.lean) imports only [definitions](../lean/BSPRRadius/Defs.lean). Its placeholders specify the comparison targets.

| Paper | Lean declarations | Inputs from the paper |
|---|---|---|
| Lemma 2 | `path_positive_mass` | The port coefficients and their row sums identify the increments. |
| Lemma 3 | `stem_gain` | Paths to outside leaves share the true stem. |
| Theorem 1 | `one_move_radius`, `radius_bounds`, `global_finite_radius` | Common-cherry contraction supplies a legal move with the stated mass and gain. |
| Proposition 4 | `sharp_disturbance` | The manuscript realizes a metric with tight slacks. |
| Lemma 5 | `robust_neighbor` | Tree cuts give the score expansion and edge lengths have a common positive lower bound. |
| Theorem 6 | `midpoint_upper_bound` | A pair of distinct topologies gives the upper bound. The lower bound uses exhaustive cut certificates. |
| Lemma 7 and Proposition 8 | `convex_reduction_preserves_error` | Published minimum-Q, initializer and global BME results give the algorithmic interpretation. |
| Theorem 9 | `opposite_ports`, `paired_norm`, `joint_improvement` | The port pairs are distinct and reversing the sibling path interchanges the directed increments. |
| Theorem 9 | `joint_bounds`, `joint_finite_radius`, `radius_limits` | A finite search space with the supplied improving-move implications gives the local optimum statement. |

The sign convention in `scoreGain` is the coefficient before the move minus the coefficient afterward. When the sum of gains is positive, at least one move strictly decreases the score. The paper derives the port correspondence and argues termination of strict descent on the finite topology set. The executable enumerations are external to the kernel proofs.
