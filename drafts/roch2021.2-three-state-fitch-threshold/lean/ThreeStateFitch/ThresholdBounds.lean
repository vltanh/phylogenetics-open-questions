import ThreeStateFitch.Algebra

/-! Exact rational isolation used to compare the nonlinear certificate with
the earlier linear-instability boundary. Source-reviewed, uncompiled draft. -/
namespace ThreeStateFitch
noncomputable section

lemma equilibriumData_strict_brackets {r w : ℝ} (hs : equilibriumData r w) :
    (5831/10000 : ℝ) < r ∧ r < 5832/10000 ∧
      (6949/10000 : ℝ) < w ∧ w < 695/1000 := by
  rcases hs with ⟨hr, hr', hp, hw, hw', hwroot⟩
  have hr0 : 0 ≤ r := by linarith
  have hplo : cubic (5831/10000 : ℝ) < 0 := by norm_num [cubic]
  have hphi : 0 < cubic (5832/10000 : ℝ) := by norm_num [cubic]
  have hrlo : (5831/10000 : ℝ) < r := by
    by_contra h
    have hle : r ≤ (5831/10000 : ℝ) := le_of_not_gt h
    have hm := cubic_strictMono.monotoneOn hr0
      (show (0:ℝ) ≤ 5831/10000 by norm_num) hle
    linarith
  have hrhi : r < (5832/10000 : ℝ) := by
    by_contra h
    have hle : (5832/10000 : ℝ) ≤ r := le_of_not_gt h
    have hm := cubic_strictMono.monotoneOn
      (show (0:ℝ) ≤ 5832/10000 by norm_num) hr0 hle
    linarith
  have hwlo : (6949/10000 : ℝ) < w := by
    by_contra h
    have hle : w ≤ (6949/10000 : ℝ) := le_of_not_gt h
    have h1 : 0 ≤ (6949/10000-w)*(6949/10000+w+1+r) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (r-5831/10000)*(1-6949/10000) :=
      mul_nonneg (by linarith) (by norm_num)
    nlinarith
  have hwhi : w < (695/1000 : ℝ) := by
    by_contra h
    have hle : (695/1000 : ℝ) ≤ w := le_of_not_gt h
    have h1 : 0 ≤ (w-695/1000)*(w+695/1000+1+r) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (5832/10000-r)*(1-695/1000) :=
      mul_nonneg (by linarith) (by norm_num)
    nlinarith
  exact ⟨hrlo, hrhi, hwlo, hwhi⟩

/-- These strict bounds locate the old boundary inside the certified interval,
and put the new lower endpoint strictly below that boundary. -/
theorem multiplier_rational_bounds {r w : ℝ} (hs : equilibriumData r w) :
    (80/61 : ℝ) < multiplier r w ∧ multiplier r w < 25/19 := by
  obtain ⟨hrlo, hrhi, hwlo, hwhi⟩ := equilibriumData_strict_brackets hs
  have hDpos : 0 < denominator r := by
    linarith [(denominator_bounds hs.1 hs.2.1).1]
  have hDne : denominator r ≠ 0 := ne_of_gt hDpos
  have hk : multiplier r w = 2*(3+r-2*r^2+w)/denominator r := by
    dsimp [multiplier, equilibrium, x, y, z]
    field_simp [hDne]
    ring
  constructor
  · rw [hk]
    apply (lt_div_iff₀ hDpos).mpr
    have hsq : 0 ≤ (5832/10000-r)*(5832/10000+r) :=
      mul_nonneg (by linarith) (by linarith)
    unfold denominator
    nlinarith
  · rw [hk]
    apply (div_lt_iff₀ hDpos).mpr
    have hsq : 0 ≤ (r-5831/10000)*(r+5831/10000) :=
      mul_nonneg (by linarith) (by linarith)
    unfold denominator
    nlinarith

end
end ThreeStateFitch
