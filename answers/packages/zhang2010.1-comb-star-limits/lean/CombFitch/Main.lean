import CombFitch.Limits

/-!
Main results are proved, with no additional assumptions, in:
  Finite: comb_factorization, collapsed_accuracy_closed, exact_error,
          hard_star_three_gap, hard_star_three_strict;
  Bounds: defect_energy, gain_minimum_iff, gain_maximum_iff,
          burst_bound, finite_error_bound;
  Limits: saturation_iff, saturation_forces_growth, collapsed_joint_limit.

This file deliberately adds no wrapper assumptions. The Challenge copies the
definitions and states the same results independently.
-/
