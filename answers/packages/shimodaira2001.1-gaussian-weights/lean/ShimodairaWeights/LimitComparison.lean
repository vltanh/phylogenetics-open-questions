module

public import ShimodairaWeights.Normal

@[expose] public section

open ProbabilityTheory Set

namespace ShimodairaWeights

private theorem symmetric_shift_decreases (k a : ℝ) (hk : 0 < k) (ha : 0 < a) :
    normalCDF (k - a) + normalCDF (k + a) < 2 * normalCDF k := by
  let f : ℝ → ℝ := fun x => normalCDF (k - x) + normalCDF (k + x)
  have hDeriv (x : ℝ) :
      HasDerivAt f
        (-gaussianPDFReal 0 1 (k - x) + gaussianPDFReal 0 1 (k + x)) x := by
    have hL := (normal_deriv (k - x)).comp x ((hasDerivAt_id x).const_sub k)
    have hR := (normal_deriv (k + x)).comp x ((hasDerivAt_id x).const_add k)
    change HasDerivAt ((fun y => normalCDF (k - y)) + (fun y => normalCDF (k + y))) _ x
    simpa [Function.comp_def] using hL.add hR
  have hAnti : StrictAntiOn f (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · exact (continuous_iff_continuousAt.mpr fun x => (hDeriv x).continuousAt).continuousOn
    intro x hx
    have hx0 : 0 < x := by simpa using hx
    rw [(hDeriv x).deriv]
    have hSq : (k - x)^2 < (k + x)^2 := by nlinarith [mul_pos hk hx0]
    have hPDF : gaussianPDFReal 0 1 (k + x) < gaussianPDFReal 0 1 (k - x) := by
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      apply mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith))
      positivity
    linarith
  have h := hAnti (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show a ∈ Ici 0 from ha.le) ha
  simpa [f, two_mul] using h

/-- The two strict inequalities between the limiting expected sizes in Theorem 2. -/
theorem limiting_size_reverses (a b z k p q : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < k) (hzk : z < k)
    (hp : normalCDF z = p) (hq : normalCDF k = q) (hpq : q * q = p) :
    q * normalCDF (k - a) + q * normalCDF (k + a) + p < p + p + p ∧
      normalCDF (z - b) + normalCDF (z - b) + normalCDF (z + b) <
        q * normalCDF (k - b) + q * normalCDF (k - b) + normalCDF (z + b) := by
  have hQ : 0 < q := hq ▸ normalCDF_positive k
  constructor
  · have h := mul_lt_mul_of_pos_left (symmetric_shift_decreases k a hk ha) hQ
    rw [hq] at h
    nlinarith
  · have hRat := (gaussian_ratio_increases b hb).1 hzk
    have hPz := normalCDF_positive z
    have hPk := normalCDF_positive k
    unfold ratio at hRat
    rw [div_lt_div_iff₀ hPz hPk, hp, hq, ← hpq] at hRat
    have hLt : normalCDF (z - b) < q * normalCDF (k - b) := by
      apply (mul_lt_mul_iff_of_pos_left hQ).mp
      nlinarith
    linarith

end ShimodairaWeights
