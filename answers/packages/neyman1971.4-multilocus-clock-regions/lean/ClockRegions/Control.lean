module
public import ClockRegions.Blocks
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {n : ℕ}

theorem entry_control (b R d e δ : ℝ) (hb : 0 < b ∧ b < 1) (hd : d ≤ R) (he : e ≤ R)
    (near : |matchProbability b d - matchProbability b e| ≤ δ) :
    |d-e| ≤ Real.exp R * δ / (1-b) := by
  have one (x y : ℝ) (hx : x ≤ R)
      (h : |matchProbability b y - matchProbability b x| ≤ δ) :
      x - y ≤ Real.exp R * δ / (1-b) := by
    rw [le_div_iff₀ (sub_pos.mpr hb.2)]
    calc
      (x-y) * (1-b) ≤ (Real.exp (x-y) - 1) * (1-b) :=
        mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr (Real.add_one_le_exp _))
          (sub_nonneg.mpr hb.2.le)
      _ = Real.exp x * (matchProbability b y - matchProbability b x) := by
        have cancel : Real.exp x * Real.exp (-x) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        unfold matchProbability
        rw [sub_eq_add_neg x y, Real.exp_add]
        linear_combination (1-b) * cancel
      _ ≤ Real.exp x * δ :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (Real.exp_pos x).le
      _ ≤ Real.exp R * δ :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) ((abs_nonneg _).trans h)
  refine abs_le.mpr ⟨?_, one d e hd (by rwa [abs_sub_comm])⟩
  linarith only [one e d he near]

theorem age_control {P : Type} (a c : P → ℝ) (r s L δ : ℝ)
    (lo : 0 < L) (lr : L ≤ r) (ls : L ≤ s)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1)
    (xa : ∃ i, a i = 1) (xc : ∃ i, c i = 1)
    (near : ∀ i, |r*a i - s*c i| ≤ δ) :
    |r-s| ≤ δ ∧ ∀ i, |a i - c i| ≤ 2*δ/L := by
  have hr := (lo.trans_le lr).le
  have hs := (lo.trans_le ls).le
  obtain ⟨x, hx⟩ := xa
  obtain ⟨y, hy⟩ := xc
  have rate : |r-s| ≤ δ := by
    apply abs_le.mpr
    constructor
    · have h := (abs_le.mp (near y)).1
      rw [hy, mul_one] at h
      linarith only [h, mul_le_of_le_one_right hr (ha y).2]
    · have h := (abs_le.mp (near x)).2
      rw [hx, mul_one] at h
      linarith only [h, mul_le_of_le_one_right hs (hc x).2]
  refine ⟨rate, fun i => ?_⟩
  rw [le_div_iff₀ lo, mul_comm]
  calc
    L * |a i - c i| ≤ r * |a i - c i| := mul_le_mul_of_nonneg_right lr (abs_nonneg _)
    _ = |r * (a i - c i)| := by rw [abs_mul, abs_of_nonneg hr]
    _ = |r*a i - s*c i + (s-r)*c i| := by congr 1; ring
    _ ≤ |r*a i - s*c i| + |(s-r)*c i| := abs_add_le _ _
    _ ≤ δ + δ := by
      rw [abs_mul, abs_of_nonneg (hc i).1, abs_sub_comm s r]
      exact add_le_add (near i) ((mul_le_of_le_one_right (abs_nonneg _) (hc i).2).trans rate)
    _ = 2*δ := (two_mul δ).symm

end ClockRegions
