module

public import BirthDeathDiversity.AnalyticDefs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace BirthDeathDiversity

open MeasureTheory Set

theorem waiting_density_integral {N : ℝ} (hN : 0 < N) :
    (∫ t in Ioi (0 : ℝ), waitingDensity N t) = 1 := by
  unfold waitingDensity
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (one_div_pos.mpr hN))]
  simp [ne_of_gt hN]

theorem conditional_dissimilarity_formula {N s : ℝ} (hN : 0 < N)
    (hs : 0 ≤ s) (divergence : ℝ) :
    conditionalDissimilarity N s divergence =
      (3 / 4 : ℝ) * (1 - Real.exp (-s * divergence) / (1 + s * N)) := by
  have hN0 : N ≠ 0 := ne_of_gt hN
  have hrate : 0 < 1 / N + s := add_pos_of_pos_of_nonneg (one_div_pos.mpr hN) hs
  have hden : 0 < 1 + s * N := by positivity
  have hf : IntegrableOn (fun t : ℝ => Real.exp (-(1 / N) * t)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos (one_div_pos.mpr hN)) 0
  have hg : IntegrableOn (fun t : ℝ =>
      Real.exp (-s * divergence) * Real.exp (-(1 / N + s) * t)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hrate) 0).const_mul _
  have heq (t : ℝ) : waitingDensity N t * jcDissimilarity s (divergence + t) =
      (3 / (4 * N)) * (Real.exp (-(1 / N) * t) -
        Real.exp (-s * divergence) * Real.exp (-(1 / N + s) * t)) := by
    unfold waitingDensity jcDissimilarity
    rw [show -s * (divergence + t) = -s * divergence + -s * t by ring,
      Real.exp_add,
      show -(1 / N + s) * t = -(1 / N) * t + -s * t by ring,
      Real.exp_add]
    ring
  unfold conditionalDissimilarity
  simp_rw [heq]
  rw [integral_const_mul, integral_sub hf hg, integral_const_mul,
    integral_exp_mul_Ioi (neg_neg_of_pos (one_div_pos.mpr hN)),
    integral_exp_mul_Ioi (neg_neg_of_pos hrate)]
  simp only [mul_zero, Real.exp_zero]
  field_simp
  <;> ring

theorem within_species_formula {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) :
    conditionalDissimilarity N s 0 = (3 / 4 : ℝ) * (s * N / (1 + s * N)) := by
  rw [conditional_dissimilarity_formula hN hs]
  simp only [mul_zero, Real.exp_zero]
  have hd : 1 + s * N ≠ 0 := ne_of_gt (by positivity : 0 < 1 + s * N)
  field_simp
  <;> ring

end BirthDeathDiversity
