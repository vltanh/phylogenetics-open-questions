module

public import SweepTracts.LogOdds

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable (n : ℕ) (w : ℝ) (k : ℕ) (hn : 0 < n) (hw : 1 < w)

include hn hw in
theorem share_range (hk : k ≤ n) : 0 ≤ share n w k ∧ share n w k ≤ 1 := by
  have hw' : 0 < w := by linarith
  have h₁ : 0 < w-1 := sub_pos.mpr hw
  unfold share
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  linarith [show (k:ℝ) ≤ n by exact_mod_cast hk]

include hn hw in
theorem share_absorb : share n w 0 = 0 ∧ share n w n = 1 := by
  have hw' : 0 < w := by linarith
  have h₁ : 0 < w-1 := sub_pos.mpr hw
  unfold share
  exact ⟨by simp,(div_eq_one_iff_eq (by positivity)).mpr (by ring)⟩

include hn hw in
private theorem share_positive (hk : 0 < k) : 0 < share n w k := by
  have hw' : 0 < w := by linarith
  have h₁ : 0 < w-1 := sub_pos.mpr hw
  unfold share
  positivity

include hw in
/-- `lem:counts` Lower bound on the drift as a function of current count. -/
theorem drift_comparison (hk : 0 < k) (hk' : k < n) :
    odds n k + driftGap w k ≤
      Real.log ((n+1:ℝ)*share n w k) - Real.log (n*(1-share n w k)+1:ℝ) := by
  have hn := hk.trans hk'
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₁ : (k:ℝ)+1 ≤ n := by exact_mod_cast hk'
  have h₂ : 0 < (k:ℝ) := by exact_mod_cast hk
  have hw' : 0 < w := by linarith
  have hw₀ : 0 < w-1 := sub_pos.mpr hw
  have hu := sub_nonneg.mpr (share_range n w k hn hw hk'.le).2
  have hp := share_positive n w k hn hw hk
  have ht : 0 < (n:ℝ)-k+1 := by linarith
  unfold odds driftGap
  rw [← Real.log_div (by positivity) ht.ne',← Real.log_mul (by positivity) (by positivity),
    ← Real.log_div (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [le_div_iff₀ (by positivity)]
  unfold share
  field_simp
  nlinarith only [mul_nonneg (show 0 ≤ w-1 by linarith) (show
    0 ≤ (n:ℝ)*((n:ℝ)-k+1)-2*k by nlinarith),mul_nonneg (show 0 ≤ w+1 by linarith) ht.le]

include hw in
/-- `lem:counts` One-step extinction probability for rare carriers. -/
theorem extinction (K : ℝ) (hk : k < n) (hs : (k:ℝ) ≤ K) (hn' : 2*K ≤ n) :
    Real.exp (-2*w*K) ≤ offspringLaw n w k 0 := by
  have h : (k:ℝ) < n := by exact_mod_cast hk
  have hw' : 0 < w := by linarith
  have h₁ : 0 < w-1 := sub_pos.mpr hw
  have h₂ : 0 < (n:ℝ)-k := by linarith
  have hn₀ : 0 < (n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have he : 1-share n w k = (n-k:ℝ) / (n+(w-1)*k) := by
    unfold share
    field_simp
    ring
  have h₃ : 0 < 1-share n w k := he.symm ▸ (show 0 < (n-k:ℝ)/(n+(w-1)*k) by positivity)
  simp [offspringLaw,offspring]
  rw [← Real.log_le_log_iff (Real.exp_pos _) (pow_pos h₃ n),Real.log_exp,Real.log_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h₃) hn₀.le)
  rw [he]
  field_simp
  nlinarith [mul_nonneg (by linarith : 0 ≤ K) (by linarith : 0 ≤ (n:ℝ)-2*k),
    mul_le_mul_of_nonneg_left hs hn₀.le]

end SweepTracts
