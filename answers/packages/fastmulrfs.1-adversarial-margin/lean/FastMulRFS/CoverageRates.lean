module
public import FastMulRFS.CoverageDefs
public import FastMulRFS.CounterexampleThinning

@[expose] public section
namespace FastMulRFS.Counterexample

private lemma dense_parameters (C : ℝ) (hC : 1000000 ≤ C) :
    0 < denseBirth C ∧ denseBirth C ≤ 1 ∧ 0 < denseSurvival C ∧
    denseSurvival C ≤ 1/30 ∧ denseBirth C * C = denseSurvival C := by
  have hc : 0 < C := by linarith
  have h4 := pow_le_pow_left₀ (by norm_num) hC 4
  have h3 := pow_le_pow_left₀ (by norm_num) hC 3
  unfold denseBirth denseSurvival
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_, by positivity,
    (div_le_iff₀ (by positivity)).mpr ?_, ?_⟩
  · linarith
  · linarith
  · field_simp

/-- Bounds for multi-species copies and missing species. `thm:coverage` -/
theorem dense_defect_and_absence (C : ℝ) (hC : 1000000 ≤ C) :
    defectProbability (denseBirth C) (denseSurvival C) 0 ≤ 15/C^2 ∧
    geometricPGF (denseBirth C) (1-denseSurvival C) ≤ 1/C := by
  obtain ⟨ha,ha1,hs,hs1,he⟩ := dense_parameters C hC
  have hc : 0 < C := by linarith
  constructor
  · apply (defect_bound _ _ _ ha ha1 hs.le (by linarith) le_rfl zero_le_one).trans
    unfold denseBirth denseSurvival
    field_simp
    linarith
  have hx := mul_nonneg ha.le (show 0 ≤ 1-denseSurvival C by linarith)
  have hd : 0 < 1 - (1-denseBirth C)*(1-denseSurvival C) := by nlinarith
  apply (div_le_div_iff₀ hd hc).mpr
  nlinarith [mul_nonneg (mul_nonneg ha.le hs.le) hc.le]

/-- Bounds for the thinned geometric law. `thm:coverage` -/
theorem dense_mass_bounds (C : ℝ) (hC : 1000000 ≤ C) :
    (∀ j, 0 ≤ denseMass C j ∧ denseMass C j ≤ 1/C) ∧
    1/(14*C) ≤ denseMass C 5 := by
  let a := denseBirth C
  let s := denseSurvival C
  let u := exactlyOne s
  let D := thinningDen a u
  let t := thinningPositive a u
  let r := thinningRatio a u
  have hc : 0 < C := by linarith
  obtain ⟨ha,ha1,hs,hs1,he⟩ : 0 < a ∧ a ≤ 1 ∧ 0 < s ∧ s ≤ 1/30 ∧ a*C = s :=
    dense_parameters C hC
  obtain ⟨hu1, hu2⟩ : 5*s ≤ u ∧ u ≤ 6*s := exactly_one_bounds s hs hs1
  obtain ⟨hd, ht, ht', hr, hr'⟩ := thinning_bounds a u ha ha1 (by linarith) (by linarith)
  change 0 < D at hd
  change 0 < t at ht
  change t ≤ 1 at ht'
  change 0 ≤ r at hr
  change r < 1 at hr'
  have hdu : u ≤ D := by
    unfold D thinningDen
    nlinarith [mul_nonneg ha.le (show 0 ≤ 1-u by linarith)]
  have hdl : D ≤ 7*s := by
    unfold D thinningDen
    nlinarith [show 0 ≤ a*u by exact mul_nonneg ha.le (by linarith)]
  have hi : 1-r = a/D := by
    change 1 - (1-a)*u/D = a/D
    field_simp
    unfold D thinningDen
    ring
  have hlo : 1/(7*C) ≤ 1-r := by
    rw [hi]
    apply (div_le_div_iff₀ (by positivity) hd).mpr
    linarith
  have hhi : 1-r ≤ 1/C := by
    rw [hi]
    apply (div_le_div_iff₀ hd hc).mpr
    linarith
  have hr9 : 9/10 ≤ r := by
    linarith [show 1/C ≤ 1/10 by exact (div_le_iff₀ hc).mpr (by linarith)]
  have ht9 : 9/10 ≤ t := by
    apply hr9.trans
    exact div_le_div_of_nonneg_right (by nlinarith : (1-a)*u ≤ u) hd.le
  constructor
  · intro j
    change 0 ≤ t * (1-r) * r^j ∧ t * (1-r) * r^j ≤ 1/C
    have h1 := sub_nonneg.mpr hr'.le
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ 1 * (1-r) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right ht' h1)
        (pow_le_one₀ hr hr'.le) (by positivity) (by positivity)
      _ ≤ _ := by simpa using hhi
  · change 1/(14*C) ≤ t * (1-r) * r^5
    calc
      _ ≤ 9/10 * (1/(7*C)) * (9/10)^5 := by field_simp; norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul ht9 hlo (by positivity) ht.le)
        (pow_le_pow_left₀ (by norm_num) hr9 5) (by positivity)
        (mul_nonneg ht.le (sub_nonneg.mpr hr'.le))

/-- Summation of the visible split probability bound. `thm:coverage` -/
theorem dense_visibility_bound (C : ℝ) (hC : 1000000 ≤ C) (v : ℕ → ℝ) (q : ℝ)
    (mass : HasSum (fun j => denseMass C j * v j) q)
    (envelope : ∀ j, v j ≤ 128 * (j+1) * (5/6 : ℝ)^(j+1)) :
    q ≤ 3840/C := by
  have hv : HasSum (fun j : ℕ => (1/C) * (128 * (j+1) * (5/6:ℝ)^(j+1))) (3840/C) := by
    have h := ((hasSum_coe_mul_geometric_of_norm_lt_one
        (by norm_num : ‖(5/6 : ℝ)‖ < 1)).add
      (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 5/6) (by norm_num))).mul_left
        (1/C * 128 * (5/6))
    convert h using 1
    · ext j
      rw [pow_succ]
      ring
    · ring
  refine hasSum_le (fun j => ?_) mass hv
  obtain ⟨h,h'⟩ := (dense_mass_bounds C hC).1 j
  exact (mul_le_mul_of_nonneg_left (envelope j) h).trans
    (mul_le_mul_of_nonneg_right h' (by positivity))

end FastMulRFS.Counterexample
