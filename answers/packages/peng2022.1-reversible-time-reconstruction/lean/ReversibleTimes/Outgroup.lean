module

public import ReversibleTimes.Histories

@[expose] public section

noncomputable section
open Set MeasureTheory
namespace ReversibleTimes

/-- Probability that at least two of three lineages survive a branch. -/
def threeSurvival (c s : ℝ) : ℝ :=
  Real.exp (-(3 * c) * s) +
    ∫ x : ℝ in 0..s, 3 * c * Real.exp (-(3 * c) * x) * Real.exp (-c * (s - x))

/-- Unfinished ingroup at the outgroup split, with internal durations b and s. -/
def unfinished (c b s : ℝ) : ℝ :=
  (1 - Real.exp (-c * b)) * Real.exp (-c * s) +
  Real.exp (-c * b) * threeSurvival c s

theorem three_survival_exact {c : ℝ} (hc : 0 < c) (s : ℝ) :
    threeSurvival c s = (3 * Real.exp (-c * s) - Real.exp (-c * s) ^ 3) / 2 := by
  have h : (fun x : ℝ => 3 * c * Real.exp (-(3 * c) * x) * Real.exp (-c * (s - x))) =
      fun x => 3 * c * Real.exp (-c * s) * Real.exp (-(2 * c) * x) := by
    funext x
    rw [mul_assoc, mul_assoc (3 * c) (Real.exp (-c * s)), ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have he (n : ℕ) : Real.exp (-(n * c) * s) = Real.exp (-c * s) ^ n := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have h₂ := he 2
  have h₃ := he 3
  norm_num only [Nat.cast_ofNat] at h₂ h₃
  unfold threeSurvival
  rw [h, intervalIntegral.integral_const_mul, exponential_finite (show 0 < 2 * c by positivity),
    h₂, h₃]
  field_simp
  ring

theorem unfinished_exact {c : ℝ} (hc : 0 < c) (b s : ℝ) :
    unfinished c b s = Real.exp (-c * s) +
      Real.exp (-c * b) * Real.exp (-c * s) * (1 - Real.exp (-c * s) ^ 2) / 2 := by
  rw [unfinished, three_survival_exact hc]
  ring

theorem unfinished_bounds {c b s : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hs : 0 < s) :
    0 < Real.exp (-c * s) ∧ Real.exp (-c * s) ≤ unfinished c b s ∧
    unfinished c b s ≤ 3 * Real.exp (-c * s) / 2 ∧ unfinished c b s < 1 := by
  have hu := Real.exp_pos (-c * s)
  have hv : Real.exp (-c * s) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hz : Real.exp (-c * b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [unfinished_exact hc]
  set u := Real.exp (-c * s)
  set z := Real.exp (-c * b)
  have h : 0 ≤ 1 - u ^ 2 := by nlinarith
  have m : z * u * (1 - u ^ 2) ≤ u * (1 - u ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hu.le hz) h
  refine ⟨hu, le_add_of_nonneg_right (by positivity), ?_, ?_⟩
  · nlinarith [show 0 ≤ u ^ 3 by positivity]
  · nlinarith [show 0 < (1 - u) ^ 2 * (2 + u) by
      have : 0 < 1 - u := by linarith
      positivity]

theorem unfinished_error {δ r r' : ℝ} (hδ : 0 ≤ δ) (p : ℝ)
    (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1) :
    |(1 - δ) * p + δ * r - ((1 - δ) * p + δ * r')| ≤ δ := by
  rw [show (1 - δ) * p + δ * r - ((1 - δ) * p + δ * r') = δ * (r - r') by ring,
    abs_mul, abs_of_nonneg hδ]
  exact mul_le_of_le_one_right hδ (abs_le.mpr ⟨by linarith [hr.1, hr'.2],
    by linarith [hr.2, hr'.1]⟩)

theorem separated_after_truncation {x y x' y' δ ε : ℝ} (hx : |x - x'| ≤ δ)
    (hy : |y - y'| ≤ ε) (hgap : δ + ε < |x - y|) : x' ≠ y' := by
  intro h
  subst y'
  have := abs_sub_le x x' y
  rw [abs_sub_comm x' y] at this
  linarith

end ReversibleTimes
