module
public import ExactLevelTwo.Results
public section
namespace ExactLevelTwoChallenge
open Finset
open scoped Classical BigOperators
open ExactLevelTwo

/-- Lemma 1, reduction of the absolute input guarantee to generator ratios. -/
theorem absolute_reduction : IsGreatest ratios (3*tau 2-1) := by
  exact ExactLevelTwo.absolute_reduction

/-- Lemma 2, uniqueness of the interior critical parameter. -/
theorem critical_parameter : ∃! p : ℝ, 1/2 < p ∧ p < 2/3 ∧ P p = 0 := by
  exact ExactLevelTwo.critical_parameter

/-- Lemma 2, isolation of the degree-six guarantee. -/
theorem root_isolation : ∃! z : ℝ, isolated z := by
  exact ExactLevelTwo.root_isolation

/-- Lemma 2, exact four-side core maximum. -/
theorem core_maximum (z : ℝ) (hz : isolated z) : IsGreatest coreValues (3*z-1) := by
  exact ExactLevelTwo.core_maximum z hz

/-- Lemma 3, four excluded generator types. -/
theorem noncandidate_certificate (g : Shape) (other : g ≠ .l2a) (I : Finset ℕ) (w : ℕ → ℝ)
    (hw : admissible g I w) : sixA g I w ≤ (8312/10000)*denom I w := by
  exact ExactLevelTwo.noncandidate_certificate g other I w hw

/-- Lemma 3, remaining generator and all its recursive-side choices. -/
theorem candidate_certificate (z : ℝ) (hz : isolated z) (I : Finset ℕ) (w : ℕ → ℝ)
    (hw : admissible .l2a I w) : sixA .l2a I w ≤ (3*z-1)*denom I w := by
  exact ExactLevelTwo.candidate_certificate z hz I w hw

/-- Theorem 4, value of the universal level-two guarantee. -/
theorem exact_constant : isolated (tau 2) := by
  exact ExactLevelTwo.exact_constant

/-- Theorem 4, arbitrary finite input at the sharp absolute fraction. -/
theorem finite_guarantee (n : ℕ) (hn : 3 ≤ n) (T : Finset Triple)
    (subset : T ⊆ profile n) (nonempty : T.Nonempty) :
    ∃ N : Network, Valid N n 2 ∧ tau 2 * (T.card : ℝ) ≤ score N T := by
  exact ExactLevelTwo.finite_guarantee n hn T subset nonempty

end ExactLevelTwoChallenge
