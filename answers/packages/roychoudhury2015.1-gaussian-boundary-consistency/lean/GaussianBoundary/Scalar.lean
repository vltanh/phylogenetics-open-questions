module

public import GaussianBoundary.Defs

@[expose] public section

noncomputable section
open scoped Topology BigOperators
open Filter

namespace GaussianBoundary

theorem scalar_gap_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ scalarGap x := by
  dsimp [scalarGap]
  linarith [Real.log_le_sub_one_of_pos hx]

theorem scalar_gap_zero_iff {x : ℝ} (hx : 0 < x) : scalarGap x = 0 ↔ x = 1 := by
  constructor
  · intro h
    by_contra hne
    have := Real.log_lt_sub_one_of_pos hx hne
    dsimp [scalarGap] at h
    linarith
  · rintro rfl
    simp [scalarGap]

/-- The key quantitative barrier, simultaneously controlling large and small eigenvalues. -/
theorem sqrt_gap {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x - 1) ^ 2 ≤ scalarGap x := by
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at hl
  have hs := Real.sq_sqrt hx.le
  dsimp [scalarGap]
  nlinarith

theorem sqrt_deviation {x d : ℝ} (hx : 0 < x) (hd : scalarGap x ≤ d) :
    |Real.sqrt x - 1| ≤ Real.sqrt d := by
  have hh : |Real.sqrt x - 1| ^ 2 ≤ d := by
    simpa only [sq_abs] using (sqrt_gap hx).trans hd
  exact Real.le_sqrt_of_sq_le hh

theorem eigenvalue_deviation {x d : ℝ} (hx : 0 < x) (hd : scalarGap x ≤ d) :
    |x - 1| ≤ spectralRadiusBound d := by
  have hs := sqrt_deviation hx hd
  have hx2 := Real.sq_sqrt hx.le
  have hupper : Real.sqrt x + 1 ≤ 2 + Real.sqrt d := by
    have := (le_abs_self (Real.sqrt x - 1)).trans hs
    linarith
  calc
    |x - 1| = |Real.sqrt x - 1| * (Real.sqrt x + 1) := by
      rw [← abs_of_nonneg (show 0 ≤ Real.sqrt x + 1 by positivity), ← abs_mul]
      congr 1
      nlinarith
    _ ≤ Real.sqrt d * (2 + Real.sqrt d) :=
      mul_le_mul hs hupper (by positivity) (Real.sqrt_nonneg _)
    _ = spectralRadiusBound d := rfl

theorem eigenvalue_interval {x d : ℝ} (hx : 0 < x)
    (hd : scalarGap x ≤ d) (hd1 : d < 1) :
    (1 - Real.sqrt d) ^ 2 ≤ x ∧ x ≤ (1 + Real.sqrt d) ^ 2 := by
  have hd0 := (scalar_gap_nonneg hx).trans hd
  have hs := abs_le.mp (sqrt_deviation hx hd)
  have hsmall : Real.sqrt d < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hd1)
  have hx2 := Real.sq_sqrt hx.le
  have hlo : 1 - Real.sqrt d ≤ Real.sqrt x := by linarith [hs.1]
  have hup : Real.sqrt x ≤ 1 + Real.sqrt d := by linarith [hs.2]
  constructor
  · calc
      (1 - Real.sqrt d) ^ 2 ≤ (Real.sqrt x) ^ 2 :=
        (sq_le_sq₀ (by linarith) (Real.sqrt_nonneg x)).2 hlo
      _ = x := hx2
  · calc
      x = (Real.sqrt x) ^ 2 := hx2.symm
      _ ≤ (1 + Real.sqrt d) ^ 2 :=
        (sq_le_sq₀ (Real.sqrt_nonneg x) (by positivity)).2 hup

/-- Explicit bounds for every nonnegative likelihood-excess level, not only small levels. -/
theorem scalar_sublevel_bounds {x d : ℝ} (hx : 0 < x) (hd : scalarGap x ≤ d) :
    Real.exp (-d - 1) ≤ x ∧ x ≤ 2 * (d + Real.log 2) := by
  have hlo : -d - 1 ≤ Real.log x := by
    dsimp [scalarGap] at hd
    linarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < x / 2 by positivity)
  rw [Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hlog
  constructor
  · simpa only [Real.exp_log hx] using Real.exp_le_exp.mpr hlo
  · dsimp [scalarGap] at hd
    linarith

theorem spectral_bound_tendsto {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => spectralRadiusBound (d n)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => Real.sqrt (d n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hd
  simpa [spectralRadiusBound] using hs.mul (tendsto_const_nhds.add hs)

end GaussianBoundary
