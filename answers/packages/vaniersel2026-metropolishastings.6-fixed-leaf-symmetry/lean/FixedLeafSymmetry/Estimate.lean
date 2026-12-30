module

public import FixedLeafSymmetry.Count
public import FixedLeafSymmetry.Parallel
public import FixedLeafSymmetry.Seed

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation FixedLeafSymmetry.Proof

noncomputable section

open scoped Classical

variable {n : ℕ}

variable {r : ℕ}

/-- A geometric sum of the lower tiers, with the most recent tier at power zero. -/
def history (n r : ℕ) : ℝ :=
  ∑ j ∈ range r, (growthBase : ℝ) ^ (r - 1 - j) * total n j

theorem history_nonneg (n r : ℕ) : 0 ≤ history n r := by
  unfold history
  positivity

theorem history_step (n r : ℕ) :
    history n (r + 1) = total n r + (growthBase : ℝ) * history n r := by
  rw [history, sum_range_succ, history, mul_sum, add_comm]
  congr 1
  · simp
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [show r + 1 - 1 - j = r - 1 - j + 1 by omega, pow_succ', mul_assoc]

theorem total_le (n r : ℕ) : (total n r : ℝ) ≤ history n (r + 1) := by
  rw [history_step]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (history_nonneg _ _))

theorem weighted_fold (n r : ℕ) :
    (moved n (r + 1) : ℝ) ≤ 4 * ((n : ℝ)+r) * (growthBase : ℝ)^2 * history n r := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr (fold_bound n (r+1))
  rw [Nat.add_sub_cancel] at hh
  push_cast at hh
  refine hh.trans ?_
  rw [history, mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  have h : (2 : ℝ) * (n + (j : ℝ)) ≤ 4 * ((n : ℝ)+r) := by
    exact_mod_cast (show 2 * (n + j) ≤ 4 * (n+r) by omega)
  rw [show r + 1 - j = 2 + (r - 1 - j) by omega, pow_add]
  calc
    _ ≤ 4 * ((n : ℝ)+r) * ((growthBase : ℝ)^2 * (growthBase : ℝ)^(r-1-j)) * total n j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    _ = _ := by ring

theorem doubled_growth (hr : 32 ≤ n + r) :
    2 * ((n : ℝ) + r + 1) * weight n r ≤ weight n (r + 1) := by
  have h := growth n r
  push_cast at h
  have hm : 2 * ((n : ℝ) + r) + r = arcCount n r + (1 : ℝ) := by
    exact_mod_cast (show 2 * (n+r) + r = arcCount n r + 1 by unfold arcCount; omega)
  have hb : 32 ≤ (n : ℝ) + r := by exact_mod_cast hr
  have hle : 8 * ((n : ℝ)+r+1) * ((r : ℝ)+1) ≤ (arcCount n r : ℝ) * (arcCount n r - 1 : ℝ) := by
    rw [show (arcCount n r : ℝ) = 2 * ((n : ℝ)+r)+r-1 by linarith]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ (n : ℝ) + r by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 4 * ((r : ℝ) + 1) by positivity)
  linarith only [h, mul_le_mul_of_nonneg_right hle (weight_nonneg n r)]

namespace Estimate

/-- Bounds propagated together across successive ranks. -/
structure Control (n : ℕ) (L : ℝ) (r : ℕ) : Prop where
  current : history n (r+1) ≤ L * weight n r
  delayed : 128 * (growthBase : ℝ)^2 * history n r ≤ L * weight n r
  exceptional : 64 * (moved n r : ℝ) ≤ L * weight n r

variable {L : ℝ}

theorem start (hn : 0 < n) (hr : 2 ≤ r) : ∃ L, 64 ≤ L ∧ Control n L r := by
  have hw := weight_pos hn hr
  let b := history n (r+1) + 128 * (growthBase : ℝ)^2 * history n r + 64 * moved n r
  have h₁ := history_nonneg n (r+1)
  have h₂ : 0 ≤ 128 * (growthBase : ℝ)^2 * history n r := by
    have := history_nonneg n r
    positivity
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨64 + b / weight n r, le_add_of_nonneg_right (by positivity), ?_⟩
  constructor <;> rw [add_mul, div_mul_cancel₀ _ hw.ne'] <;> unfold b <;> linarith

theorem shift (hr : 32 ≤ n+r) (hl : 64 ≤ L) :
    2 * ((n : ℝ)+r+1) * (L * weight n r) ≤ L * weight n (r+1) := by
  linarith only [mul_le_mul_of_nonneg_left (doubled_growth hr) (show 0 ≤ L by linarith)]

theorem Control.next (hr : 32 ≤ n+r)
    (hb : 64 * growthBase ^ 2 ≤ n + r) (hl : 64 ≤ L) (h : Control n L r) :
    Control n L (r+1) := by
  have hshift := shift hr hl
  have hw := weight_nonneg n (r+1)
  have hL : 0 ≤ L := by linarith
  have hd : 128 * (growthBase : ℝ)^2 * history n (r+1) ≤ L * weight n (r+1) := by
    have hs : 64 * (growthBase : ℝ)^2 ≤ (n : ℝ) + r := by exact_mod_cast hb
    exact le_trans (mul_le_mul (by linarith : 128 * (growthBase : ℝ)^2 ≤ 2 * ((n : ℝ)+r+1))
      h.current (history_nonneg _ _) (by positivity)) hshift
  have he : 64 * (moved n (r+1) : ℝ) ≤ L * weight n (r+1) := by
    linarith only [weighted_fold n r, hshift,
      mul_le_mul_of_nonneg_left h.delayed (show 0 ≤ 2*((n : ℝ)+r+1) by positivity),
      mul_nonneg (show 0 ≤ (growthBase : ℝ)^2 by positivity) (history_nonneg n r)]
  refine ⟨?_, hd, he⟩
  have hc : (1 : ℝ) ≤ growthBase := by
    exact_mod_cast (show 1 ≤ growthBase from growthBase_pos)
  have hist : 128 * growthBase * history n (r+1) ≤ L * weight n (r+1) :=
    le_trans (mul_le_mul_of_nonneg_right (by nlinarith : 128 * (growthBase : ℝ) ≤
      128 * (growthBase : ℝ)^2) (history_nonneg n (r+1))) hd
  have hprev : 32 * (simple n r : ℝ) ≤ L * weight n r := by
    linarith only [simple_le n r, h.exceptional,
      mul_le_mul_of_nonneg_right hl (weight_nonneg n r)]
  have hm : 2 * ((arcCount n r : ℝ)+1) ≤ 7 * ((n : ℝ)+r+1) := by
    exact_mod_cast (show 2 * (arcCount n r + 1) ≤ 7 * (n + r + 1) by unfold arcCount; omega)
  have hup : 4 * ((arcCount n r : ℝ)+1) * total n r ≤ 7 * (L * weight n (r+1)) := by
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ (total n r : ℝ) by positivity),
      mul_le_mul_of_nonneg_left ((total_le n r).trans h.current)
        (show 0 ≤ (n : ℝ)+r+1 by positivity), hshift]
  have hsp : 128 * (arcCount n r : ℝ) * simple n r ≤ 7 * (L * weight n (r+1)) := by
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ (simple n r : ℝ) by positivity),
      mul_le_mul_of_nonneg_left hprev (show 0 ≤ (n : ℝ)+r+1 by positivity), hshift,
      show 0 ≤ (simple n r : ℝ) by positivity]
  have hp := Nat.cast_le (α := ℝ) |>.mpr (parallel_bound n r)
  push_cast at hp
  rw [history_step]
  linarith only [hp, simple_le n (r+1), hist, he, hup, hsp, mul_le_mul_of_nonneg_right hl hw,
    mul_nonneg hL hw]

end Estimate

end
end FixedLeafSymmetry
