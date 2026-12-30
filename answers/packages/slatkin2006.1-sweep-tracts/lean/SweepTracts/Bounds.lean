module

public import Mathlib

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable (q t : ℝ)

theorem smooth_envelope (c : ℝ) (hq : 0 < q) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hc : c * (1-t) ≤ 12*q*t) (hc' : c ≤ 1) :
    c ≤ 13*q*t / (1-(1-q)*t) := by
  have hpos : 0 < 1-(1-q)*t := by
    rcases ht.eq_or_lt with h | h
    · simp [←h]
    · nlinarith [mul_pos hq h]
  apply (le_div_iff₀ hpos).mpr
  linarith [mul_le_mul_of_nonneg_right hc' (mul_nonneg hq.le ht)]

theorem threshold_bound (c p d α : ℝ)
    (hp : 0 < p) (hp' : p < 1) (ha : 0 < α)
    (hc : c * (1-Real.exp (-d)) ≤ 12*q*Real.exp (-d)) (he : c = α*p*(1-p)) :
    d ≤ 12*q/(α*p*(1-p)) := by
  have hc' : 0 < c := he.symm ▸ mul_pos (mul_pos ha hp) (sub_pos.mpr hp')
  rw [← he, le_div_iff₀ hc']
  rw [Real.exp_neg] at hc
  have hx := Real.exp_pos d
  field_simp at hc
  linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp d) hc'.le]

end SweepTracts
