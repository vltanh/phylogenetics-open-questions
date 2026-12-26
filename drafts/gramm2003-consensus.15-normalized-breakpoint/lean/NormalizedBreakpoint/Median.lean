module
public import NormalizedBreakpoint.Branch
public section
open Real
namespace NormalizedBreakpoint

/-- Proposition 2. Above the budget in input count, a feasible solution appears in the profile. -/
theorem appears {α : Type*} (dist : α → α → ℕ) (separates : ∀ x y, dist x y = 0 → x = y)
    {k d : ℕ} (profile : Fin k → α) (m : α) (budget : ∑ i, dist m (profile i) ≤ d)
    (many : d < k) : ∃ i, m = profile i := by
  by_contra! absent
  have positive : ∀ i, 1 ≤ dist m (profile i) := by
    intro i
    by_contra! h
    exact absent i (separates _ _ (by omega))
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => positive i)
  simp at hh
  omega

/-- Proposition 2. Cost cutoff in the remaining alternative. -/
theorem total_cutoff (f : ℕ → ℝ) (bound : ℕ → ℕ) (cut : Cutoff f bound)
    {k d r : ℕ} (hpositive : 0 < k) (hk : k ≤ d) (hs : (d:ℝ) ≤ r * f k)
    (hf : f k ≤ k) : d ≤ r * bound r := by
  have kb := cut k r hpositive (le_trans (by exact_mod_cast hk) hs)
  have hr : 0 ≤ (r:ℝ) := by positivity
  have hkb : (k:ℝ) ≤ (bound r : ℝ) := by exact_mod_cast kb
  have dd := hs.trans (mul_le_mul_of_nonneg_left (hf.trans hkb) hr)
  exact_mod_cast dd

theorem log_le_two_sqrt {k : ℝ} (hk : 0 < k) : log k ≤ 2*sqrt k := by
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hk)
  rw [log_sqrt hk.le] at h
  linarith

/-- Theorem 1. Explicit single-exponential bounds for both of Gramm's lighter scales. -/
theorem named_scales {k x d : ℝ} (hk : 3 ≤ k) (root : mass k x = 1) (hd : 0 ≤ d) :
    exp (d*x) ≤ exp (8*d/sqrt k) ∧ exp (d*x) ≤ exp (16*d/log k) := by
  have hp : 0<k := by linarith
  have hs := sqrt_pos.mpr hp
  have hl : 0<log k := by have := log_lower hk; linarith
  have h := log_le_two_sqrt hp
  have sq := sq_sqrt hp.le
  have sqlog : log k * log k ≤ 4*k := by
    nlinarith [mul_nonneg (show 0 ≤ 2*sqrt k - log k by linarith)
      (show 0 ≤ 2*sqrt k + log k by positivity)]
  have h1 : 4*log k /k ≤ 8/sqrt k := by
    rw [div_le_div_iff₀ hp hs]
    nlinarith [mul_nonneg (show 0 ≤ 2*sqrt k - log k by linarith) hs.le]
  have h2 : 4*log k/k ≤ 16/log k := by
    rw [div_le_div_iff₀ hp hl]; linarith
  constructor
  · apply exp_le_exp.mpr
    calc d*x ≤ d*(8/sqrt k) := mul_le_mul_of_nonneg_left ((root_bounds hk root).2.trans h1) hd
         _ = _ := by ring
  · apply exp_le_exp.mpr
    calc d*x ≤ d*(16/log k) := mul_le_mul_of_nonneg_left ((root_bounds hk root).2.trans h2) hd
         _ = _ := by ring

end NormalizedBreakpoint
