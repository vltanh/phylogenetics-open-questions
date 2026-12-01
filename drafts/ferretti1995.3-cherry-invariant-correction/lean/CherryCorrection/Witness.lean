import CherryCorrection.Minimality

namespace CherryCorrection

theorem witness_matches_model (c : ℝ) (hc : c+1 ≠ 0) :
    witness c = sourceModel c (c/(c+1))
      (1/(4*(c+1))) (1/(4*(c+1)))
      (1/(4*(c+1))) (1/(8*(c+1)))
      (1/(4*(c+1))) (1/(8*(c+1))) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witness, sourceModel, tensor, latent, pair, transition] <;>
    field_simp [hc] <;> ring

theorem witness_parameters (c : ℝ) (hc : 0 < c) :
    (0 < c/(c+1) ∧ c/(c+1) < 1) ∧
    (0 < 1/(4*(c+1)) ∧ 1/(4*(c+1)) < 1/(2*c)) ∧
    (0 < 1/(8*(c+1)) ∧ 1/(8*(c+1)) < 1/(2*c)) := by
  have h1 : 0 < c+1 := by linarith
  have h2 : 0 < 2*c := by positivity
  have h4 : 0 < 4*(c+1) := by positivity
  have h8 : 0 < 8*(c+1) := by positivity
  refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
  · apply (div_lt_iff₀ h1).2
    linarith
  · apply (div_lt_div_iff₀ h4 h2).2
    linarith
  · apply (div_lt_div_iff₀ h8 h2).2
    linarith

theorem witness_normalized (c : ℝ) (hc : 0 < c) : PositiveNormalized (witness c) := by
  have hc1 : c+1 ≠ 0 := ne_of_gt (by linarith)
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [witness] <;> positivity
  · simp [witness, total, Fin.sum_univ_succ]
    field_simp [hc1]
    ring

theorem witness_anchors (c : ℝ) (hc : c+1 ≠ 0) :
    rowA (witness c) 0 = -9*c*(31*c+21)/(4096*(c+1)^3) ∧
    colA (witness c) 0 = -9*c*(31*c+21)/(4096*(c+1)^3) := by
  constructor <;> simp [witness, rowA, colA] <;> field_simp [hc] <;> ring

theorem witness_in_chart (c : ℝ) (hc : 0 < c) : InChart c (witness c) := by
  have hc1 : c+1 ≠ 0 := ne_of_gt (by linarith)
  have hn : -9*c*(31*c+21)/(4096*(c+1)^3) ≠ 0 := by
    apply div_ne_zero
    · exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hc)) (ne_of_gt (by linarith))
    · positivity
  have ha := witness_anchors c hc1
  refine ⟨ne_of_gt hc, ?_, ?_⟩
  · rw [ha.1]
    exact hn
  · rw [ha.2]
    exact hn

theorem witness_cherry_invariants (c : ℝ) (hc : 0 < c) :
    AllCherryMinors c (witness c) := by
  rw [witness_matches_model c (ne_of_gt (by linarith))]
  exact source_model_cherry_invariants _ _ _ _ _ _ _ _

theorem witness_residuals (c : ℝ) (hc : 0 < c) :
    ∀ k, residuals c (witness c) k = 0 :=
  (five_equations_iff c (witness c) (witness_in_chart c hc)).mp
    (witness_cherry_invariants c hc)

theorem normalized_bump_positive (F : Spectrum ℝ) (hF : PositiveNormalized F)
    (v : Pattern) (t : ℝ) (ht : 0 < t) :
    PositiveNormalized (normalizedBump F v t) := by
  have hden : 0 < 1+t := by linarith
  constructor
  · intro i j
    dsimp [normalizedBump, scaled, bump]
    apply mul_pos (one_div_pos.mpr hden)
    split_ifs <;> linarith [hF.1 i j]
  · exact normalized_bump_total t (ne_of_gt hden) F hF.2 v

theorem coordinate_le_one (F : Spectrum ℝ) (hF : PositiveNormalized F) (i j : Fin 4) :
    F i j ≤ 1 := by
  have hrow : F i j ≤ ∑ k, F i k :=
    Finset.single_le_sum (fun k _ => le_of_lt (hF.1 i k)) (Finset.mem_univ j)
  have hall : (∑ k, F i k) ≤ total F := by
    exact Finset.single_le_sum (f := fun k : Fin 4 => ∑ l, F k l)
      (fun k _ => Finset.sum_nonneg (fun l _ => le_of_lt (hF.1 k l)))
      (Finset.mem_univ i)
  rw [hF.2] at hall
  exact hrow.trans hall

theorem normalized_bump_distance (F : Spectrum ℝ) (hF : PositiveNormalized F)
    (v : Pattern) (t : ℝ) (ht : 0 < t) (i j : Fin 4) :
    |normalizedBump F v t i j - F i j| < t := by
  have hden : 0 < 1+t := by linarith
  have hden0 : 1+t ≠ 0 := ne_of_gt hden
  have hx := hF.1 i j
  have hx1 := coordinate_le_one F hF i j
  by_cases heq : (i,j) = v
  · have he : normalizedBump F v t i j - F i j = t*(1-F i j)/(1+t) := by
      simp [normalizedBump, scaled, bump, heq]
      field_simp [hden0]
      ring
    rw [he]
    apply abs_lt.mpr
    constructor
    · apply (lt_div_iff₀ hden).2
      nlinarith
    · apply (div_lt_iff₀ hden).2
      nlinarith
  · have he : normalizedBump F v t i j - F i j = -t*F i j/(1+t) := by
      simp [normalizedBump, scaled, bump, heq]
      field_simp [hden0]
      ring
    rw [he]
    apply abs_lt.mpr
    constructor
    · apply (lt_div_iff₀ hden).2
      nlinarith
    · apply (div_lt_iff₀ hden).2
      nlinarith

/-- The original four quadratics miss a genuine invariant, on positive normalized
spectra arbitrarily close to a strictly interior source-model distribution. -/
theorem positive_counterexample_family (c : ℝ) (hc : 0 < c) (t : ℝ) (ht : 0 < t) :
    PositiveNormalized (normalizedBump (witness c) (3,3) t) ∧
    (∀ k, original c (normalizedBump (witness c) (3,3) t) k = 0) ∧
    residuals c (normalizedBump (witness c) (3,3) t) 4 ≠ 0 ∧
    (∀ i j, |normalizedBump (witness c) (3,3) t i j - witness c i j| < t) := by
  have hw := witness_normalized c hc
  have hz := witness_residuals c hc
  have hchart := witness_in_chart c hc
  have hden : 1+t ≠ 0 := ne_of_gt (by linarith)
  have hr (k : Fin 5) := normalized_bump_residuals c t (witness c) 4 k
  have h0 : residuals c (normalizedBump (witness c) (3,3) t) 0 = 0 := by
    simpa [pivot, pivotJacobian, hz] using hr 0
  have h1 : residuals c (normalizedBump (witness c) (3,3) t) 1 = 0 := by
    simpa [pivot, pivotJacobian, hz] using hr 1
  have h2 : residuals c (normalizedBump (witness c) (3,3) t) 2 = 0 := by
    simpa [pivot, pivotJacobian, hz] using hr 2
  have h3 : residuals c (normalizedBump (witness c) (3,3) t) 3 = 0 := by
    simpa [pivot, pivotJacobian, hz] using hr 3
  refine ⟨normalized_bump_positive (witness c) hw (3,3) t ht, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · simpa [original, residuals] using h0
    · simpa [original, residuals] using h1
    · simpa [original, residuals] using h2
    · simpa [original, residuals] using h3
  · have he : residuals c (normalizedBump (witness c) (3,3) t) 4 =
        (1/(1+t))^2 * (t * (-c * rowA (witness c) 0)) := by
      simpa [pivot, pivotJacobian, hz] using hr 4
    rw [he]
    exact mul_ne_zero (pow_ne_zero 2 (div_ne_zero one_ne_zero hden))
      (mul_ne_zero (ne_of_gt ht) (mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hc)) hchart.2.1))
  · intro i j
    exact normalized_bump_distance (witness c) hw (3,3) t ht i j

end CherryCorrection
