module
public import GroupElimination.ExamplesComb
public import GroupElimination.ExamplesPDA
import Mathlib.Tactic
public noncomputable section
namespace GroupElimination

theorem example_moments :
    comb.q 1 1 = 0 ∧ pda.q 1 1 = 1/8 ∧ yule.q 1 1 = 1/5 := by
  norm_num [comb, pda, yule, odd, fac, Nat.factorial]

theorem example_quartets :
    split comb 2 2 = 0 ∧ split pda 2 2 = 1/15 ∧ split yule 2 2 = 1/9 := by
  rw [comb_split_zero (by decide) (by decide), pda_split (by decide) (by decide),
    yule_split (by decide) (by decide)]
  norm_num [odd, fac, Nat.factorial]

end GroupElimination
