module
public import RandomClippedNJ.Rows
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

theorem localUniformWindow (L K : ℕ → ℕ) (a C : ℝ)
    (ha : 0 < a) (hC : 0 ≤ C)
    (hK : ∀ᶠ n in atTop, (K n : ℝ) ≤ C * Real.log (n : ℝ) ^ 3)
    (hbudget : Tendsto (fun n => Real.log (L n : ℝ) * Real.log (n : ℝ)^2 / Real.sqrt n)
      atTop (nhds 0)) :
    Tendsto (fun n => rowTolerance n (K n) (a * Real.log (L n))) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ =>
      C * (Real.log (L n : ℝ) + Real.log n) * Real.log n * Real.sqrt (n * Real.log n) / n)
      atTop (nhds 0) := by
  let H := fun n : ℕ => Real.log (L n : ℝ) + Real.log n
  have hl : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  have hH : ∀ n, 0 ≤ H n := fun n =>
    add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have hn : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 3 / Real.sqrt n) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ)
      (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_natCast, Real.sqrt_eq_rpow] using
      h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h : Tendsto (fun n : ℕ => H n * Real.log (n : ℝ) ^ 2 / Real.sqrt n) atTop
      (nhds 0) := by
    rw [← add_zero (0 : ℝ)]
    exact (hbudget.add hn).congr' (Eventually.of_forall fun n => by unfold H; ring)
  constructor
  · refine row_budget L K a ha H ?_ ?_ ?_
    · filter_upwards [hl] with n hn'
      exact hn'.trans (le_add_of_nonneg_left (Real.log_natCast_nonneg _))
    · exact Eventually.of_forall fun n => le_add_of_nonneg_right (Real.log_natCast_nonneg _)
    have hlim := (h.pow 2).const_mul C
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards with n
      have := Real.log_natCast_nonneg n
      positivity
    filter_upwards [hK] with n hk
    have := Real.log_natCast_nonneg n
    calc
      _ ≤ H n ^ 2 * (C * Real.log (n : ℝ) ^ 3) * Real.log (n : ℝ) / n := by gcongr
      _ = _ := by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  · have hlim := h.const_mul C
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards with n
      have := Real.log_natCast_nonneg n
      have := Real.log_natCast_nonneg (L n)
      positivity
    filter_upwards [hl, eventually_gt_atTop (0 : ℕ)] with n hn' hn''
    have hs : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨Real.log_natCast_nonneg _, le_self_pow₀ hn' (by decide)⟩
    have hr : 0 < (n : ℝ) := by exact_mod_cast hn''
    have hs' := Real.sqrt_pos.mpr hr
    have := Real.log_natCast_nonneg n
    have := hH n
    rw [Real.sqrt_mul hr.le]
    calc
      _ ≤ C * H n * Real.log (n : ℝ) * (Real.sqrt n * Real.log n) / n := by
        change C * H n * Real.log (n : ℝ) * _ / n ≤ _
        gcongr
      _ = _ := by
        field_simp
        rw [Real.sq_sqrt hr.le]

theorem polynomialSeparation (b c α : ℝ) (hb : 0 < b) (hc : 0 < c) (hα : 2 < α)
    (hgap : b < 2*c*(α+2)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/4 ∧
      b/2 + ε < c*((1-ε)*(α-ε) + (2-ε) - 2*ε) := by
  have hδ : 0 < min (1/4 : ℝ) (min b (min c (α-2))) :=
    lt_min (by norm_num) (lt_min hb (lt_min hc (sub_pos.mpr hα)))
  have hf : Continuous (fun ε : ℝ => b/2 + ε) := by fun_prop
  have hg : Continuous (fun ε : ℝ => c*((1-ε)*(α-ε) + (2-ε) - 2*ε)) := by fun_prop
  have hp := (hf.tendsto 0).eventually_lt (hg.tendsto 0) (by
    simp only [add_zero, sub_zero, one_mul, mul_zero]
    linarith)
  obtain ⟨ε, hε, hu, hw⟩ := ((show ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε from
    self_mem_nhdsWithin).and (((eventually_lt_nhds hδ).and hp).filter_mono
      nhdsWithin_le_nhds)).exists
  exact ⟨ε, hε, (lt_min_iff.mp hu).1, hw⟩

end RandomClippedNJ
