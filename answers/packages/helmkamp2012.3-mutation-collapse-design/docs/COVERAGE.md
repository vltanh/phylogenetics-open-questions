# Paper–Lean correspondence

All namespace references below are `MutationCollapse`. Independent Palomar declarations use `MutationCollapseChallenge` with identical definitions and theorem statements. Both independent files import only Mathlib.

| Paper result | Lean targets | Scope |
|---|---|---|
| Theorem 1: exact integrated law and recurrence | `exact_zero_law`, `zero_law_zero`, `zero_law_one`, `zero_law_recurrence` | Actual interval integral, finite binomial sum, arbitrary real nonnegative rate for the algebraic identities |
| Proposition 2: diminishing survival gains | `zero_law_bounds`, `zero_law_antitone`, `zero_law_convex`, `survival_positive`, `survival_monotone`, `gain_positive`, `gain_antitone` | Valid positive channel; positive site counts for division |
| Theorem 3: finite inverse-length bounds | `zero_law_lower`, `unit_rate_closed_form`, `zero_law_upper`, `uniform_kernel_bounds` | Arbitrary length, real rate, nonnegative baseline and positive attenuation |
| Theorem 4: actual joint event law and risk bounds | `indicator_mass_nonnegative`, `indicator_mass_sum`, `literal_failure_probability`, `finite_risk_bounds`, `finite_survival_lower` | Literal Boolean vectors on an arbitrary finite index type, normalized nonnegative masses, exact event sum |
| Theorem 5: greedy and certificate optimum | `certificate_step`, `greedy_certificate`, `greedy_budget`, `certificate_optimal`, `greedy_optimal`, `optimal_site_allocation` | Actual recursively defined greedy counts, exact budget, comparison with every feasible competitor |
| Corollary 6: homogeneous balanced optimum | `balanced_allocation_optimal` | Every balanced feasible allocation, not merely one tie-breaking rule |

There are **27** targets and **15** shared model/algorithm definitions. `lean/scripts/sync.py` verifies that the independent files reproduce the definitions and the complete standalone proof source without importing the solution library into Challenge.

## Explanatory background and implementation boundary

The inverse-transform interpretation `U=exp(-E)`, the standard Jukes–Cantor pair convention, the restriction to a constant-size pair coalescent, and classical priority-queue arithmetic accounting explain the model and implementation. The Lean target is the explicit integrated channel; it does not add a hidden premise asserting the desired moment formula. All numbered analytic and finite optimization statements are represented.

No formal claim covers a general multispecies stochastic-process construction, a full gene-tree inference program, the Python implementation refinement, a bit-complexity bound, or a critical-window limiting distribution. The exact Fraction checks independently test the implemented recurrence and optimizer. These checks do not establish Lean elaboration.
