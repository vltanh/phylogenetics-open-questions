import LargeHeterogeneity.Model

open LargeHeterogeneity

namespace LargeHeterogeneityChallenge

theorem conditional_product_bound (a b : ℝ) (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) :
    (1 + a) * (1 + b) * (1 - a * b) ≤ 2 := by
  sorry

theorem cfn_large_heterogeneity (C x α : ℝ) (h : admissible 2 C x α)
    (A B t : ℝ) (hA : A = (1 - 2 * C) ^ 2 - (2 * x) ^ 2)
    (hB : B = (1 - 2 * C) ^ 2 + (2 * x) ^ 2) (ht : t = 1 - 2 * α)
    (htA : A ≤ t)
    (hgap : (1 + A) ^ 2 * Real.log 2 / 4 < 2 * (binaryGain (t * B) - binaryGain A)) :
    wrongWins (data 2 C x α) := by
  sorry

theorem cfn_explicit_region (C x α : ℝ) (h : admissible 2 C x α)
    (hC : C ∈ Set.Icc (49 / 200) (51 / 200)) (hx : 6 / 25 ≤ x)
    (hα : α ≤ 1 / 50) :
    wrongWins (data 2 C x α) := by
  sorry

set_option maxRecDepth 16384 in
theorem jc_corner_certificate (f : Params) (hf : physical f) :
    jcCornerProduct f < (5 : ℝ) ^ 160 / 2 ^ 1300 := by
  sorry

theorem jc_large_heterogeneity (C x α : ℝ) (h : admissible 4 C x α)
    (hw : 64 / 65 < jcWeight C x α) :
    wrongWins (data 4 C x α) := by
  sorry

theorem jc_explicit_region (C x α : ℝ) (h : admissible 4 C x α)
    (hC : |C - 1 / 8| ≤ 1 / 10000) (hx : 1 / 8 - 1 / 2000 ≤ x)
    (hα : α ≤ 1 / 2000) :
    wrongWins (data 4 C x α) := by
  sorry

end LargeHeterogeneityChallenge
