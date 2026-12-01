import Multilocus.Certificates
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

namespace Multilocus
open MeasureTheory Set
open scoped BigOperators
open scoped Classical

/-- Equality probability from two ordinary JC descendant transitions. -/
theorem jc_pair_pruning (a b : ℝ) (i : Fin 4) :
    (∑ j, jcTransition a i j * jcTransition b i j) = 1 / 4 + 3 / 4 * (a * b) := by
  fin_cases i <;> norm_num [jcTransition, Fin.sum_univ_succ] <;> ring

private theorem jc_exponential_factor (c s u : ℝ) :
    c * Real.exp (-c * u) * Real.exp (-2 * (s + u)) =
      (c * Real.exp (-2 * s)) * Real.exp (-(c + 2) * u) := by
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 1
  congr 1
  ring

theorem jc_pair_laplace {c : ℝ} (hc : 0 < c) (s : ℝ) :
    jcPairLaplace c s = c / (c + 2) * Real.exp (-2 * s) := by
  have h2 : 0 < c + 2 := by linarith
  unfold jcPairLaplace
  simp_rw [jc_exponential_factor]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(c + 2) < 0)]
  simp only [mul_zero, Real.exp_zero]
  field_simp [ne_of_gt h2]
  <;> ring

/-- The agreement definition equals the actual integrated JC pruning probability. -/
theorem jc_agreement_integral {c : ℝ} (hc : 0 < c) (s : ℝ) (i : Fin 4) :
    (∫ u in Ioi (0 : ℝ), c * Real.exp (-c * u) *
      ∑ j, jcTransition (Real.exp (-(s + u))) i j *
        jcTransition (Real.exp (-(s + u))) i j) = jcAgreement c s := by
  have h2 : 0 < c + 2 := by linarith
  have hsplit (u : ℝ) : c * Real.exp (-c * u) *
      (∑ j, jcTransition (Real.exp (-(s + u))) i j *
        jcTransition (Real.exp (-(s + u))) i j) =
      (c / 4) * Real.exp (-c * u) +
        (3 / 4 * (c * Real.exp (-2 * s))) * Real.exp (-(c + 2) * u) := by
    rw [jc_pair_pruning, ← Real.exp_add]
    have he : -(s + u) + -(s + u) = -2 * (s + u) := by ring
    rw [he]
    have hf := jc_exponential_factor c s u
    nlinarith
  simp_rw [hsplit]
  have hI₁ := (integrableOn_exp_mul_Ioi (by linarith : -c < 0) (0 : ℝ)).const_mul (c / 4)
  have hI₂ := (integrableOn_exp_mul_Ioi (by linarith : -(c + 2) < 0) (0 : ℝ)).const_mul
    (3 / 4 * (c * Real.exp (-2 * s)))
  rw [integral_add hI₁ hI₂, integral_const_mul, integral_const_mul,
    integral_exp_mul_Ioi (by linarith : -c < 0),
    integral_exp_mul_Ioi (by linarith : -(c + 2) < 0)]
  simp only [mul_zero, Real.exp_zero]
  unfold jcAgreement
  rw [jc_pair_laplace hc]
  field_simp [ne_of_gt hc, ne_of_gt h2]
  <;> ring

theorem jc_agreement_gap {c : ℝ} (hc : 0 < c) (s t : ℝ) :
    jcAgreement c s - jcAgreement c t =
      3 * c / (4 * (c + 2)) * (Real.exp (-2 * s) - Real.exp (-2 * t)) := by
  unfold jcAgreement
  rw [jc_pair_laplace hc, jc_pair_laplace hc]
  field_simp [ne_of_gt (by linarith : 0 < c + 2)]
  <;> ring

theorem jc_agreement_gap_pos {c s t : ℝ} (hc : 0 < c) (hst : s < t) :
    0 < jcAgreement c s - jcAgreement c t := by
  rw [jc_agreement_gap hc]
  have he : Real.exp (-2 * t) < Real.exp (-2 * s) :=
    Real.exp_lt_exp.mpr (by linarith)
  exact mul_pos (div_pos (by positivity) (by positivity)) (sub_pos.mpr he)

end Multilocus
