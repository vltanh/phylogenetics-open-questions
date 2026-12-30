module

public import Mathlib

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

open Filter Topology

/-- `thm:comparison` Lower bound on neutral survival through the internal branch. -/
theorem depth_bound (N C : ℝ) (L : ℕ) (hN : 2 ≤ N) (hL : L ≤ C*N) :
    Real.exp (-2*C) ≤ (1-1/N)^L := by
  have h : 0 < N := by linarith
  have h' : 0 < N-1 := by linarith
  have h₀ : 0 < 1-1/N := by rw [sub_pos,div_lt_iff₀ h]; linarith
  have h₁ : -(2/N) ≤ Real.log (1-1/N) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h₀)
    rw [show 1-1/N = (N-1)/N by field_simp]
    field_simp
    linarith
  rw [← Real.log_le_log_iff (Real.exp_pos _) (pow_pos h₀ _), Real.log_exp, Real.log_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
  field_simp
  linarith

/-- `thm:comparison` A sufficient ancestral cutoff. -/
theorem root_depth (N : ℝ) (J : ℕ) (hN : 2 ≤ N) (hJ : N*Real.log N ≤ J) :
    (1-1/N)^J ≤ 1/N := by
  have h : 0 < N := by linarith
  have h₀ : 0 < 1-1/N := by rw [sub_pos,div_lt_iff₀ h]; linarith
  rw [← Real.log_le_log_iff (pow_pos h₀ _) (by positivity), Real.log_pow]
  conv_rhs => rw [one_div,Real.log_inv]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h₀)
    (Nat.cast_nonneg J)) ?_
  field_simp
  linarith

private theorem threshold_estimate (N B R p α d e : ℝ)
    (hn : 0 < N) (hb : 0 < B) (hr : 0 < R) (hp : 1/3 ≤ p) (hp' : 2/3*R ≤ 1-p)
    (ha : 0 < α) (ha' : α < 1) (hd : d ≤ 12*(1/N)/(α*p*(1-p)))
    (he : (1-α)*R/(2*B) ≤ e) :
    d/e ≤ 108/(α*(1-α)*R^2) * (B/N) := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < 1-p := by linarith
  have ha₁ : 0 < 1-α := by linarith
  have h₁ : d ≤ 54/(α*N*R) := by
    refine hd.trans ?_
    have h := mul_le_mul hp hp' (by positivity) hp₀.le
    field_simp
    linarith only [h]
  have he₀ : 0 < e := lt_of_lt_of_le (by positivity) he
  rw [div_le_iff₀ he₀]
  refine h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity)))
  field_simp
  norm_num

private theorem width_estimate (N B H C R p d e : ℝ)
    (hn : 2 ≤ N) (hb : 0 < B) (hB : B ≤ C*N) (hH : H ≤ C*N)
    (hr : 0 < R) (hp : 1/3 ≤ p) (hp' : 2/3*R ≤ 1-p)
    (hd : d ≤ 26*(1/N)*Real.log (1/N)⁻¹/((1-1/N)*p*(1-p)^2))
    (he : Real.exp (-1)/(B+Real.sqrt (H*B)) ≤ e) :
    d/e ≤ 702/(Real.exp (-1)*R^2) * Real.sqrt (C*(B*Real.log N^2/N)) := by
  have hn' : 0 < N := by linarith
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hc : 0 < C := pos_of_mul_pos_left (hb.trans_le hB) hn'.le
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < 1-p := by linarith
  have hn₀ : 1/2 ≤ 1-1/N := by field_simp; linarith
  have hn₁ : 0 < 1-1/N := by linarith
  have h₁ : d ≤ 351 * Real.log N / (N*R^2) := by
    refine hd.trans ?_
    have h := mul_le_mul (mul_le_mul hn₀ hp (by norm_num) hn₁.le)
      (pow_le_pow_left₀ (by positivity) hp' 2) (by positivity) (by positivity)
    rw [show (1/N)⁻¹ = N by simp]
    refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h) ?_
    field_simp
    linarith only [le_refl (Real.log N)]
  have hs : B + Real.sqrt (H*B) ≤ 2 * Real.sqrt (C*N*B) := by
    rw [two_mul]
    exact add_le_add (Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_right hB hb.le))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hH hb.le))
  have he₀ : 0 < e := lt_of_lt_of_le (by positivity) he
  rw [div_le_iff₀ he₀]
  refine h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity)))
  have heq : Real.sqrt (C*(B*Real.log N^2/N)) = Real.sqrt (C*N*B) * Real.log N / N := by
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt (C*N*B) * Real.log N / N by positivity),
      div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    congr 1
    field_simp
  rw [heq]
  field_simp
  rw [mul_comm C N,mul_comm H B] at hs
  linarith only [mul_le_mul_of_nonneg_left hs hl]

/-- `thm:comparison` Quantitative separation under linear bounds on time depths. -/
theorem finite_comparison (N C H α : ℝ) (L B : ℕ) (d e u v : ℝ)
    (hn : 2 ≤ N) (hb : 0 < B) (hB : B ≤ L) (hL : L ≤ C*N) (hH : H ≤ C*N)
    (ha : 0 < α) (ha' : α < 1)
    (hd : let p := 1 - (2/3)*(1-1/N)^L
          d ≤ 12*(1/N)/(α*p*(1-p)))
    (he : (1-α)*(1-1/N)^B/(2*B) ≤ e)
    (hu : let p := 1 - (2/3)*(1-1/N)^L
          u ≤ 26*(1/N)*Real.log (1/N)⁻¹/((1-1/N)*p*(1-p)^2))
    (hv : Real.exp (-1)/(B+Real.sqrt (H*B)) ≤ v) :
    d/e ≤ 108/(α*(1-α)*Real.exp (-2*C)^2) * (B/N) ∧
    u/v ≤ 702/(Real.exp (-1)*Real.exp (-2*C)^2) *
      Real.sqrt (C*(B*Real.log N^2/N)) := by
  have hn' : 0 < N := by linarith
  have hb' : 0 < (B:ℝ) := by exact_mod_cast hb
  have hB' : (B:ℝ) ≤ C*N := le_trans (by exact_mod_cast hB) hL
  have hp : 1/3 ≤ 1-(2/3)*(1-1/N)^L := by
    have h₁ : 0 ≤ 1-1/N := by rw [sub_nonneg,div_le_iff₀ hn']; linarith
    linarith only [pow_le_one₀ h₁ (sub_le_self 1 (show 0 ≤ 1/N by positivity)) (n := L)]
  have hp' : 2/3*Real.exp (-2*C) ≤ 1-(1-(2/3)*(1-1/N)^L) := by
    linarith only [depth_bound N C L hn hL]
  have hr := Real.exp_pos (-2*C)
  exact ⟨threshold_estimate _ _ _ _ _ _ _ hn' hb' hr hp hp' ha ha' hd
    (le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (depth_bound N C B hn hB') (sub_nonneg.mpr ha'.le))
      (by positivity)) he),width_estimate _ _ _ _ _ _ _ _ hn hb' hB' hH hr hp hp' hu hv⟩

/-- `thm:comparison` A logarithmic sweep duration meets the scale condition. -/
theorem small_window (B : ℕ → ℝ) (b : ℝ)
    (hB : ∀ᶠ n : ℕ in atTop, 0 ≤ B n ∧ B n ≤ b*Real.log n) :
    Tendsto (fun n : ℕ => B n * Real.log n^2 / n) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun x : ℝ => Real.log x ^ 3 / x) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
    simpa only [Real.rpow_natCast,Real.rpow_one] using h
  have h₁ : Tendsto (fun n : ℕ => b * (Real.log n ^ 3 / n)) atTop (𝓝 0) := by
    simpa using (h₀.comp tendsto_natCast_atTop_atTop).const_mul b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ ?_ ?_
  · filter_upwards [hB] with n hn
    have := hn.1
    positivity
  · filter_upwards [hB] with n hn
    rw [← mul_div_assoc,pow_succ' _ 2,← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn.2 (sq_nonneg _))
      (Nat.cast_nonneg _)

/-- `thm:comparison` Both neutral-to-swept ratios tend to zero. -/
theorem vanishing_ratios (C α : ℝ) (B d e u v : ℕ → ℝ)
    (hB : Tendsto (fun n : ℕ => B n * Real.log n^2 / n) atTop (𝓝 0))
    (h : ∀ᶠ n : ℕ in atTop, 0 ≤ B n ∧ 0 ≤ d n/e n ∧ 0 ≤ u n/v n ∧
      d n/e n ≤ 108/(α*(1-α)*Real.exp (-2*C)^2) * (B n/n) ∧
      u n/v n ≤ 702/(Real.exp (-1)*Real.exp (-2*C)^2) *
        Real.sqrt (C*(B n*Real.log n^2/n))) :
    Tendsto (fun n => d n/e n) atTop (𝓝 0) ∧ Tendsto (fun n => u n/v n) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun n : ℕ => B n/n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB ?_ ?_
    · filter_upwards [h] with n hn using div_nonneg hn.1 (Nat.cast_nonneg _)
    · filter_upwards [h,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop 1)] with n hn hl
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hn.1 (one_le_pow₀ hl))
        (Nat.cast_nonneg _)
  have hd := h₀.const_mul (108/(α*(1-α)*Real.exp (-2*C)^2))
  have hu := (hB.const_mul C).sqrt.const_mul (702/(Real.exp (-1)*Real.exp (-2*C)^2))
  simp only [mul_zero,Real.sqrt_zero] at hd hu
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (h.mono fun _ hm => hm.2.1) (h.mono fun _ hm => hm.2.2.2.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (h.mono fun _ hm => hm.2.2.1) (h.mono fun _ hm => hm.2.2.2.2)⟩

end SweepTracts
