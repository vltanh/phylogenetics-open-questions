module
public import ExactLevelTwo.Defs
public section
namespace ExactLevelTwo
open Finset
open scoped Classical BigOperators

theorem absolute_reduction : IsGreatest ratios (3*tau 2-1) := by
  sorry

theorem critical_parameter : ∃! p : ℝ, 1/2 < p ∧ p < 2/3 ∧ P p = 0 := by
  sorry

theorem root_isolation : ∃! z : ℝ, isolated z := by
  sorry

theorem core_maximum (z : ℝ) (hz : isolated z) : IsGreatest coreValues (3*z-1) := by
  sorry

theorem noncandidate_certificate (g : Shape) (other : g ≠ .l2a) (I : Finset ℕ) (w : ℕ → ℝ)
    (hw : admissible g I w) : sixA g I w ≤ (8312/10000)*denom I w := by
  sorry

theorem candidate_certificate (z : ℝ) (hz : isolated z) (I : Finset ℕ) (w : ℕ → ℝ)
    (hw : admissible .l2a I w) : sixA .l2a I w ≤ (3*z-1)*denom I w := by
  sorry

theorem exact_constant : isolated (tau 2) := by
  sorry

theorem finite_guarantee (n : ℕ) (hn : 3 ≤ n) (T : Finset Triple)
    (subset : T ⊆ profile n) (nonempty : T.Nonempty) :
    ∃ N : Network, Valid N n 2 ∧ tau 2 * (T.card : ℝ) ≤ score N T := by
  sorry

end ExactLevelTwo
