module

public import SplitTolls.Defs

public section

namespace SplitTolls

open scoped BigOperators

theorem number_of_insertions (t : Tree) :
    (insertions t).length = 2 * leaves t - 1 := by
  sorry

theorem one_step (x : State) (t : Tree) :
    ((insertions t).map (observe x)).sum =
      (2 * (leaves t : ℚ) - 1) * observe x t + observe (op x) t := by
  sorry

theorem eigenmode_mean (x : State) (lambda r : ℕ) (t : Tree)
    (h : op x = (lambda : ℚ) • x) :
    growMean (observe x) r t = multiplier (leaves t) r lambda * observe x t := by
  sorry

theorem finite_mode_mean (modes : List (ℕ × State)) (r : ℕ) (t : Tree)
    (h : ∀ m ∈ modes, op m.2 = (m.1 : ℚ) • m.2) :
    growMean (observe ((modes.map Prod.snd).sum)) r t =
      (modes.map (fun m => multiplier (leaves t) r m.1 * observe m.2 t)).sum := by
  sorry

theorem power_means (r : ℕ) :
    growMean (score (evenScore 2)) r .leaf =
      multiplier 1 r 2 / 2 - 3 * multiplier 1 r 4 / 2 + multiplier 1 r 5 ∧
    growMean (score (evenScore 4)) r .leaf =
      multiplier 1 r 2 / 2 - 6 * multiplier 1 r 4 + 5 * multiplier 1 r 5 / 2 +
      15 * multiplier 1 r 6 - 9 * multiplier 1 r 7 - 21 * multiplier 1 r 8 / 2 +
      15 * multiplier 1 r 9 / 2 := by
  sorry

end SplitTolls
