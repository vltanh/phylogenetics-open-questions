module

public import NNISPRGap.Model
public import NNISPRGap.LocalGain
public import NNISPRGap.Budget

@[expose] public noncomputable section

namespace NNISPRGap

/-- **Equation 11** (`eq:improve`). Absolute log-weight range for a covered target. -/
theorem log_range {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R] [Fintype X]
    {n N : ℕ} (G : Construction Ω E X R n) (q : Scale n) (hN : abundant q N)
    {d : Fin N → X} (hd : good G.D q d) {w : Distribution Ω}
    (hw : ∀ x, covered q (G.F x) d (w x)) :
    (∀ x, 0 < w x) ∧ ∀ x, potential w (G.lift mode) x ≤ 256*(n:ℝ)^2*gap q N := by
  have hg : 0 ≤ gap q N :=
    (show 0 ≤ 256 * (n:ℝ)^2 by positivity).trans (enough q hN).2
  have hcost : gap q N ≤ (n:ℝ)^2 * gap q N :=
    le_mul_of_one_le_left hg (one_le_pow₀ (scale_bounds q).1)
  have hlo (x : Ω) : Real.exp (-(256 * (n:ℝ)^2 * gap q N)) ≤ w x := by
    calc
      _ ≤ Real.exp (-gap q N + -128 * (n:ℝ)^2 * gap q N) :=
        Real.exp_le_exp.mpr (by linarith only [hcost, hg])
      _ ≤ Real.exp (-gap q N) * peak (G.F x) d := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_left (trial_peak q G.classes G.edges hd (G.trees x))
          (Real.exp_nonneg _)
      _ ≤ w x := (hw x).1
  have hhi (x : Ω) : w x ≤ 1 := by
    obtain ⟨a, ha, hmax⟩ := (profile_max (G.F x) d).1
    exact (hw x).2.trans (hmax ▸ (likelihood_range (G.F x) d ha).2)
  have hpos (x : Ω) : 0 < w x := (Real.exp_pos _).trans_le (hlo x)
  refine ⟨hpos, fun x => ?_⟩
  have hu := Real.log_nonpos (hpos (G.lift mode)).le (hhi (G.lift mode))
  have hl := (Real.le_log_iff_exp_le (hpos x)).mpr (hlo x)
  unfold potential
  linarith only [hu, hl]

/-- **Equation 11** (`eq:improve`). Log-weight improvement for any covered target. -/
theorem log_gain {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R] [Fintype X]
    {n N : ℕ} (G : Construction Ω E X R n) (q : Scale n) (hN : abundant q N)
    {d : Fin N → X} (hd : good G.D q d) {w : Distribution Ω}
    (hw : ∀ x, covered q (G.F x) d (w x))
    {x y : Ω} (he : edit G.D q (G.F x) (G.F y)) :
    Real.log (w x) + gap q N ≤ Real.log (w y) := by
  have hpos := (log_range G q hN hd hw).1
  have hgain := edit_profile q G.edges G.classes (enough q hN).1 hd (G.trees x) (G.trees y) he
  rw [Real.le_log_iff_exp_le (hpos y), Real.exp_add, Real.exp_log (hpos x)]
  calc
    _ ≤ peak (G.F x) d * Real.exp (gap q N) :=
      mul_le_mul_of_nonneg_right (hw x).2 (Real.exp_nonneg _)
    _ = Real.exp (-gap q N) * (Real.exp (2 * gap q N) * peak (G.F x) d) := by
      rw [← mul_assoc, ← Real.exp_add, show -gap q N + 2 * gap q N = gap q N by ring, mul_comm]
    _ ≤ Real.exp (-gap q N) * peak (G.F y) d :=
      mul_le_mul_of_nonneg_left hgain (Real.exp_nonneg _)
    _ ≤ _ := (hw y).1

end NNISPRGap
