import BayesPath.Certificate
import BayesPath.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace BayesPath

/-- Affine interpolation of the two exact endpoint certificates. -/
lemma positive_between_endpoints (a b q : Real)
    (hL : 909 ≤ 7*a + 19*b) (hR : 102 ≤ a + 2*b)
    (hS : 1011 < 8*a + 21*b)
    (hqL : 7/26 < q) (hqR : q < 1/3) :
    39 - 15*q < q*a + (1-q)*b := by
  have hx : 0 < 1 - 3*q := by linarith
  have hy : 0 < 26*q - 7 := by linarith
  have hL0 : 0 ≤ 7*a + 19*b - 909 := by linarith
  have hR0 : 0 ≤ a + 2*b - 102 := by linarith
  have hsum : 0 < (1-3*q)*(7*a+19*b-909) + (26*q-7)*(a+2*b-102) := by
    rcases lt_or_eq_of_le hL0 with hp | hz
    · exact add_pos_of_pos_of_nonneg (mul_pos hx hp) (mul_nonneg hy.le hR0)
    · have hp : 0 < a + 2*b - 102 := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hx.le hL0) (mul_pos hy hp)
  nlinarith [hsum]

/-- The exact open interval on which the unresolved topology is the unique Bayes action. -/
theorem unique_iff (q : Real) :
    UniqueBayes q target ↔ 7/26 < q ∧ q < 1/3 := by
  constructor
  · intro h
    have hA := h.2 (1,4,11) (by decide) (by decide)
    have hB := h.2 (1,8,11) (by decide) (by decide)
    unfold risk at hA hB
    rw [target_costs.1, target_costs.2, witness_costs.1, witness_costs.2.1] at hA
    rw [target_costs.1, target_costs.2, witness_costs.2.2.1,
      witness_costs.2.2.2] at hB
    constructor <;> norm_num at hA hB ⊢ <;> linarith
  · rintro ⟨hqL, hqR⟩
    refine ⟨support_binary.2.1, ?_⟩
    intro T hT hne
    obtain ⟨hL, hR, hS⟩ := endpoint_certificate T hT
    have hS' : 1011 < 8 * costA T + 21 * costB T := hS.resolve_left hne
    have hL' : (909 : Real) ≤ 7*(costA T : Real)+19*(costB T : Real) := by
      exact_mod_cast hL
    have hR' : (102 : Real) ≤ (costA T : Real)+2*(costB T : Real) := by
      exact_mod_cast hR
    have hS'' : (1011 : Real) < 8*(costA T : Real)+21*(costB T : Real) := by
      exact_mod_cast hS'
    have hp := positive_between_endpoints (costA T) (costB T) q hL' hR' hS'' hqL hqR
    unfold risk
    rw [target_costs.1, target_costs.2]
    norm_num
    linarith

/-- A quantitative strict gap at the rational parameter q=2/7. -/
theorem risk_gap (T : Tree) (hT : Valid T) (hne : T ≠ target) :
    risk (2/7) target + 1/7 ≤ risk (2/7) T := by
  have h := gap_certificate T hT hne
  have h' : (246 : Real) ≤ 2*(costA T : Real)+5*(costB T : Real) := by
    exact_mod_cast h
  unfold risk
  rw [target_costs.1, target_costs.2]
  norm_num
  linarith

/-- A probability distribution on binary trees can have a unique nonbinary Bayes estimator. -/
theorem nonbinary_counterexample :
    (0 : Real) ≤ 2/7 ∧ (2/7 : Real) ≤ 1 ∧
    (∀ T ∈ classA ++ classB, Binary T) ∧
    UniqueBayes (2/7) target ∧ ¬Binary target := by
  refine ⟨by norm_num, by norm_num, support_binary.1, ?_, support_binary.2.2⟩
  exact (unique_iff (2/7)).2 (by norm_num)

end BayesPath
