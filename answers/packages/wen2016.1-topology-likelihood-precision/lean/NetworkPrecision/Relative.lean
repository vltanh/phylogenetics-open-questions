module

public import NetworkPrecision.Moment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option autoImplicit false

@[expose] public section

namespace NetworkPrecision
noncomputable section
open Finset

open MeasureTheory ProbabilityTheory Real
open scoped Classical ENNReal NNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → ℝ} {z y d : ℝ} {s : ℕ}

lemma upper_log (h : 0 < z) : exp (log (1+z)) - 1 - log (1+z) ≤
    log (1+z) * z - z^2 / (z+2) := by
  rw [Real.exp_log (by positivity)]
  have k := mul_le_mul_of_nonneg_left (le_log_one_add_of_nonneg h.le)
    (show 0 ≤ 1+z by positivity)
  have t : (1+z) * (2*z/(z+2)) = z + z^2/(z+2) := by field_simp; ring
  linarith

lemma lower_log (h : 0 < z ∧ z < 1) : exp (-log (1+z)) - 1 - -log (1+z) ≤
    log (1+z) * z - z^2 / (z+2) := by
  have hp := h.1
  have j := self_le_sinh_iff.mpr (log_nonneg (show 1 ≤ 1+z by linarith))
  rw [sinh_eq] at j
  linarith [upper_log hp]

lemma relative_mgf (hm : Measurable f) (hb : ∀ w, f w ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 ≤ ∫ x, f x ∂μ) (hy : exp z - 1 - z ≤ y) :
    mgf (fun w => f w - ∫ x, f x ∂μ) μ z ≤ exp ((∫ x, f x ∂μ) * y) := by
  simp only [sub_eq_add_neg, mgf_add_const]
  apply (mul_le_mul_of_nonneg_right (bounded_mgf hm hb z) (exp_pos _).le).trans
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hy hp])

lemma relative_exp (hm : Measurable f) (hb : ∀ w, f w ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 ≤ ∫ x, f x ∂μ) (hs : 0 < (s : ℝ)) (hz : 0 < z ∧ z < 1) :
    (copies μ s).real {w | |(∑ j, f (w j)) / (s:ℝ) - ∫ x, f x ∂μ| > (∫ x, f x ∂μ) * z} ≤
      2 * exp (-((s:ℝ) * (z^2/(z+2)*(∫ x, f x ∂μ)))) := by
  have h := log_pos (show 1 < 1+z by linarith [hz.1])
  apply (two_tails hm hb hs h (relative_mgf hm hb hp (upper_log hz.1))
    (relative_mgf hm hb hp (lower_log hz)) _).trans
  exact le_of_eq (by ring_nf)

lemma delta_bound {δ a s : ℝ} (hd : 0 < δ ∧ δ < 1) (h : log (2/δ) ≤ s*a) :
    2 * exp (-(s*a)) ≤ δ := by
  have pos := hd.1
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm]
  exact (div_le_iff₀ pos).mp (le_exp_of_log_le h)

lemma delta_log {δ : ℝ} (hd : 0 < δ ∧ δ < 1) : 0 < log (2/δ) :=
  log_pos ((one_lt_div hd.1).mpr (by linarith [hd.2]))

end
end NetworkPrecision
