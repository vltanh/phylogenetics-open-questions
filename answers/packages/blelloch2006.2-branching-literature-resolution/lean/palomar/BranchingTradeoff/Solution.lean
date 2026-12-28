import BranchingTradeoff.Main

set_option autoImplicit false

namespace BranchingTradeoffChallenge
open BranchingTradeoff

/- Proposition 2.1: admissibility -/
theorem cost_admissible : Admissible cost := by
  exact BranchingTradeoff.cost_admissible

/- Proposition 2.1: maximality -/
theorem admissible_le_cost (F : ℕ → ℕ → ℚ) (hF : Admissible F) (b c : ℕ) :
    F b c ≤ cost b c := by
  exact BranchingTradeoff.admissible_le_cost F hF b c

/- Theorem 2.2: exact envelope bound -/
theorem shiftedCost_upper (b c : ℕ) : shiftedCost b c ≤ 2 * potential b c := by
  exact BranchingTradeoff.shiftedCost_upper b c

/- Theorem 2.2: admissible recurrence bound -/
theorem recurrence_upper (F : ℕ → ℕ → ℚ) (hF : Admissible F) (b c : ℕ) :
    F b c + 1 ≤ 2 * potential b c := by
  exact BranchingTradeoff.recurrence_upper F hF b c

/- Corollary 2.3 -/
theorem rectangle_bound (F : ℕ → ℕ → ℚ) (hF : Admissible F)
    (b c q : ℕ) (hb : b ≤ q) (hc : c ≤ q) :
    F b c + 1 ≤ 2 * (324 / 17 : ℚ) ^ q := by
  exact BranchingTradeoff.rectangle_bound F hF b c q hb hc

/- Lemma 2.4 -/
theorem state_guess_tradeoff (g b c : ℕ) :
    (2 : ℚ) ^ g * potential b c ≤ potential (g + b) c := by
  exact BranchingTradeoff.state_guess_tradeoff g b c

/- Theorem 3.1 -/
theorem exact_enclosure (b c : ℕ) :
    |shiftedCost b c - potential b c| ≤ errorBudget b c := by
  exact BranchingTradeoff.exact_enclosure b c

/- Corollary 3.2 -/
theorem diagonal_enclosure (q : ℕ) :
    |shiftedCost q q - (324 / 17 : ℚ) ^ q| ≤ 3 * (72 / 17 : ℚ) ^ q := by
  exact BranchingTradeoff.diagonal_enclosure q

/- Theorem 3.3 -/
theorem diagonal_rate (q : ℕ) :
    (324 / 17 : ℚ) ^ q / 3 ≤ shiftedCost q q ∧
      shiftedCost q q ≤ 2 * (324 / 17 : ℚ) ^ q := by
  exact BranchingTradeoff.diagonal_rate q

/- Proposition 3.4: lower bound -/
theorem product_base_optimal (a d : ℚ) (ha : 18 ≤ a) (hd : 0 ≤ d)
    (hsplit : a + d ≤ a * d) : (324 / 17 : ℚ) ≤ a * d := by
  exact BranchingTradeoff.product_base_optimal a d ha hd hsplit

/- Proposition 3.4: attainment -/
theorem product_base_attained :
    (18 : ℚ) + 18 / 17 = 18 * (18 / 17) ∧
      (18 : ℚ) * (18 / 17) = 324 / 17 := by
  exact BranchingTradeoff.product_base_attained

end BranchingTradeoffChallenge
