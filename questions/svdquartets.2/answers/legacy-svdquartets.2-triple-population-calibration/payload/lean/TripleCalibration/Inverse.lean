import TripleCalibration.Coalescent

namespace TripleCalibration
noncomputable section

theorem attenuation_properties {c : ℝ} (hc : 0 < c) :
    0 < attenuation c ∧ attenuation c < 1 ∧ populationRate (attenuation c) = c := by
  have h2 : 0 < c + 2 := by linarith
  refine ⟨div_pos hc h2, ?_, ?_⟩
  · exact (div_lt_one h2).2 (by linarith)
  · unfold populationRate attenuation
    field_simp [ne_of_gt h2]
    <;> ring

theorem populationRate_properties {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    0 < populationRate a ∧ attenuation (populationRate a) = a := by
  have hd : 0 < 1 - a := by linarith
  constructor
  · exact div_pos (by positivity) hd
  · unfold populationRate attenuation
    field_simp [ne_of_gt hd]
    <;> ring

theorem rateRatio_bounds {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    0 < rateRatio a ∧ rateRatio a < 1 := by
  have hd : 0 < (1 + a) ^ 2 := sq_pos_of_pos (by linarith)
  constructor
  · exact div_pos (by positivity) hd
  · unfold rateRatio
    apply (div_lt_one hd).2
    nlinarith [sq_pos_of_pos (by linarith : 0 < 1 - a)]

theorem rateRatio_le_iff {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) : rateRatio a ≤ rateRatio b ↔ a ≤ b := by
  have haD : 0 < (1 + a) ^ 2 := sq_pos_of_pos (by linarith)
  have hbD : 0 < (1 + b) ^ 2 := sq_pos_of_pos (by linarith)
  have hab : a * b < 1 := calc
    a * b < 1 * b := mul_lt_mul_of_pos_right ha1 hb
    _ < 1 := by simpa using hb1
  rw [rateRatio, rateRatio, div_le_div_iff₀ haD hbD]
  constructor
  · intro h
    by_contra hn
    have hba : b < a := lt_of_not_ge hn
    have hp : 0 < (a - b) * (1 - a * b) := mul_pos (sub_pos.mpr hba) (by linarith)
    nlinarith
  · intro h
    have hp : 0 ≤ (b - a) * (1 - a * b) := mul_nonneg (sub_nonneg.mpr h) (by linarith)
    nlinarith

theorem ratio_map {a u v : ℝ} (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) :
    ratio (pairMap a u) (pairMap a v) (thirdMap a u v) = rateRatio a := by
  have hd : 1 + a ≠ 0 := ne_of_gt (by linarith : 0 < 1 + a)
  unfold ratio pairMap thirdMap rateRatio
  field_simp [ne_of_gt ha, ne_of_gt hu, ne_of_gt hv, hd]
  <;> ring

theorem pairMap_pos {a u : ℝ} (ha : 0 < a) (hu : 0 < u) : 0 < pairMap a u := by
  unfold pairMap
  positivity

theorem thirdMap_pos {a u v : ℝ} (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) :
    0 < thirdMap a u v := by
  unfold thirdMap
  positivity

theorem maps_feasible {a u v : ℝ} (hp : Parameters a u v) :
    Feasible (pairMap a u) (pairMap a v) (thirdMap a u v) := by
  rcases hp with ⟨ha, ha1, hv, hvu, hu1⟩
  have hu : 0 < u := lt_of_lt_of_le hv hvu
  have hx := pairMap_pos ha hu
  have hz := pairMap_pos ha hv
  have hy := thirdMap_pos ha hu hv
  have hxa : pairMap a u ≤ a := by
    unfold pairMap
    have hs : u ^ 2 ≤ 1 := by simpa using (sq_le_sq₀ hu.le (by norm_num : (0 : ℝ) ≤ 1)).2 hu1
    simpa using mul_le_mul_of_nonneg_left hs ha.le
  have hzx : pairMap a v ≤ pairMap a u := by
    unfold pairMap
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ hv.le hu.le).2 hvu) ha.le
  have hx1 : pairMap a u < 1 := lt_of_le_of_lt hxa ha1
  have hden : 0 < pairMap a u * pairMap a v ^ 2 := by positivity
  have hr := ratio_map ha hu hv
  have hrlt : ratio (pairMap a u) (pairMap a v) (thirdMap a u v) < 1 := by
    rw [hr]
    exact (rateRatio_bounds ha ha1).2
  have hlt : thirdMap a u v ^ 2 < pairMap a u * pairMap a v ^ 2 := by
    simpa [ratio] using (div_lt_one hden).1 hrlt
  have hrlo : rateRatio (pairMap a u) ≤
      ratio (pairMap a u) (pairMap a v) (thirdMap a u v) := by
    rw [hr]
    exact (rateRatio_le_iff hx hx1 ha ha1).2 hxa
  have hlo : 4 * pairMap a u ^ 2 * pairMap a v ^ 2 ≤
      thirdMap a u v ^ 2 * (1 + pairMap a u) ^ 2 := by
    have hd : 0 < (1 + pairMap a u) ^ 2 := sq_pos_of_pos (by linarith)
    have h := (div_le_div_iff₀ hd hden).1 hrlo
    dsimp [rateRatio, ratio] at h
    nlinarith
  exact ⟨hz, hzx, hx1, hy, hlt, hlo⟩

theorem parameters_unique {a u v b r s : ℝ}
    (hp : Parameters a u v) (hq : Parameters b r s)
    (hx : pairMap a u = pairMap b r) (hz : pairMap a v = pairMap b s)
    (hy : thirdMap a u v = thirdMap b r s) : a = b ∧ u = r ∧ v = s := by
  rcases hp with ⟨ha, ha1, hv, hvu, hu1⟩
  rcases hq with ⟨hb, hb1, hs, hsr, hr1⟩
  have hu := lt_of_lt_of_le hv hvu
  have hr := lt_of_lt_of_le hs hsr
  have he : rateRatio a = rateRatio b := by
    rw [← ratio_map ha hu hv, ← ratio_map hb hr hs, hx, hz, hy]
  have hab : a = b := le_antisymm
    ((rateRatio_le_iff ha ha1 hb hb1).1 he.le)
    ((rateRatio_le_iff hb hb1 ha ha1).1 he.ge)
  subst b
  have hu2 : u ^ 2 = r ^ 2 := (mul_left_cancel₀ (ne_of_gt ha)) hx
  have hv2 : v ^ 2 = s ^ 2 := (mul_left_cancel₀ (ne_of_gt ha)) hz
  exact ⟨rfl, (sq_eq_sq₀ hu.le hr.le).1 hu2, (sq_eq_sq₀ hv.le hs.le).1 hv2⟩

private theorem inverse_scalar {R : ℝ} (hR : 0 < R) (hR1 : R < 1) :
    let a := (1 - Real.sqrt (1 - R)) / (1 + Real.sqrt (1 - R))
    0 < a ∧ a < 1 ∧ rateRatio a = R := by
  let d := Real.sqrt (1 - R)
  have hd : 0 < d := Real.sqrt_pos.2 (by linarith)
  have hd2 : d ^ 2 = 1 - R := Real.sq_sqrt (by linarith)
  have hd1 : d < 1 := by nlinarith
  have hden : 0 < 1 + d := by linarith
  have ha : 0 < (1 - d) / (1 + d) := div_pos (by linarith) hden
  have ha1 : (1 - d) / (1 + d) < 1 := (div_lt_one hden).2 (by linarith)
  change 0 < (1 - d) / (1 + d) ∧ (1 - d) / (1 + d) < 1 ∧ _
  refine ⟨ha, ha1, ?_⟩
  unfold rateRatio
  apply (div_eq_iff (ne_of_gt (sq_pos_of_pos (by linarith :
    0 < 1 + (1 - d) / (1 + d))))).2
  field_simp [ne_of_gt hden]
  nlinarith [hd2]

theorem inverse_realizes {x z y : ℝ} (hf : Feasible x z y) :
    Parameters (inverseA x z y) (inverseU x z y) (inverseV x z y) ∧
    pairMap (inverseA x z y) (inverseU x z y) = x ∧
    pairMap (inverseA x z y) (inverseV x z y) = z ∧
    thirdMap (inverseA x z y) (inverseU x z y) (inverseV x z y) = y := by
  rcases hf with ⟨hz, hzx, hx1, hy, hupper, hlower⟩
  have hx : 0 < x := lt_of_lt_of_le hz hzx
  have hden : 0 < x * z ^ 2 := by positivity
  have hR : 0 < ratio x z y := div_pos (sq_pos_of_pos hy) hden
  have hR1 : ratio x z y < 1 := (div_lt_one hden).2 hupper
  obtain ⟨ha, ha1, hRinv⟩ := inverse_scalar hR hR1
  change 0 < inverseA x z y at ha
  change inverseA x z y < 1 at ha1
  change rateRatio (inverseA x z y) = ratio x z y at hRinv
  have hlo : rateRatio x ≤ ratio x z y := by
    unfold rateRatio ratio
    apply (div_le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 + x)) hden).2
    nlinarith
  have hxa : x ≤ inverseA x z y :=
    (rateRatio_le_iff hx hx1 ha ha1).1 (hlo.trans_eq hRinv.symm)
  have hu : 0 < inverseU x z y := Real.sqrt_pos.2 (div_pos hx ha)
  have hv : 0 < inverseV x z y := Real.sqrt_pos.2 (div_pos hz ha)
  have hvu : inverseV x z y ≤ inverseU x z y :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hzx ha.le)
  have hu1 : inverseU x z y ≤ 1 := by
    apply Real.sqrt_le_iff.2
    exact ⟨by norm_num, by simpa using (div_le_one ha).2 hxa⟩
  have hux : pairMap (inverseA x z y) (inverseU x z y) = x := by
    unfold pairMap inverseU
    rw [Real.sq_sqrt (div_nonneg hx.le ha.le)]
    field_simp [ne_of_gt ha]
  have hvz : pairMap (inverseA x z y) (inverseV x z y) = z := by
    unfold pairMap inverseV
    rw [Real.sq_sqrt (div_nonneg hz.le ha.le)]
    field_simp [ne_of_gt ha]
  refine ⟨⟨ha, ha1, hv, hvu, hu1⟩, hux, hvz, ?_⟩
  have hh := ratio_map ha hu hv
  rw [hux, hvz, hRinv] at hh
  have he : thirdMap (inverseA x z y) (inverseU x z y) (inverseV x z y) ^ 2 = y ^ 2 :=
    (div_left_inj₀ (ne_of_gt hden)).1 hh
  have hpos := thirdMap_pos ha hu hv
  exact (sq_eq_sq₀ hpos.le hy.le).1 he

/-- Complete image theorem, including simultaneous divergence (`x=z`) and
zero cherry age (the non-strict final inequality). -/
theorem feasible_iff_realizable (x z y : ℝ) : Feasible x z y ↔ Realizable x z y := by
  constructor
  · intro hf
    exact ⟨inverseA x z y, inverseU x z y, inverseV x z y, inverse_realizes hf⟩
  · rintro ⟨a, u, v, hp, rfl, rfl, rfl⟩
    exact maps_feasible hp

theorem inverse_recovers {a u v : ℝ} (hp : Parameters a u v) :
    inverseA (pairMap a u) (pairMap a v) (thirdMap a u v) = a ∧
    inverseU (pairMap a u) (pairMap a v) (thirdMap a u v) = u ∧
    inverseV (pairMap a u) (pairMap a v) (thirdMap a u v) = v := by
  obtain ⟨hq, hx, hz, hy⟩ := inverse_realizes (maps_feasible hp)
  exact parameters_unique hq hp hx hz hy

theorem explicit_rate_inverse {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    populationRate a = 1 / Real.sqrt (1 - rateRatio a) - 1 := by
  have hden : 1 + a ≠ 0 := ne_of_gt (by linarith : 0 < 1 + a)
  have hnum : 1 - a ≠ 0 := ne_of_gt (by linarith : 0 < 1 - a)
  have hd : 0 ≤ (1 - a) / (1 + a) := div_nonneg (by linarith) (by linarith)
  have hsq : 1 - rateRatio a = ((1 - a) / (1 + a)) ^ 2 := by
    unfold rateRatio
    field_simp [hden]
    <;> ring
  rw [hsq, Real.sqrt_sq hd]
  unfold populationRate
  field_simp [hden, hnum]
  <;> ring

theorem pair_fibre {x a : ℝ} (hx : 0 < x) (hxa : x ≤ a) (ha1 : a < 1) :
    0 < Real.sqrt (x / a) ∧ Real.sqrt (x / a) ≤ 1 ∧
    pairMap a (Real.sqrt (x / a)) = x := by
  have ha := lt_of_lt_of_le hx hxa
  refine ⟨Real.sqrt_pos.2 (div_pos hx ha), ?_, ?_⟩
  · exact Real.sqrt_le_iff.2 ⟨by norm_num, by simpa using (div_le_one ha).2 hxa⟩
  · unfold pairMap
    rw [Real.sq_sqrt (div_nonneg hx.le ha.le)]
    field_simp [ne_of_gt ha]

theorem parameters_time_coordinates {a u v : ℝ} (hp : Parameters a u v) :
    0 ≤ -Real.log u ∧ -Real.log u ≤ -Real.log v ∧
    Real.exp (-(-Real.log u)) = u ∧ Real.exp (-(-Real.log v)) = v := by
  rcases hp with ⟨ha, ha1, hv, hvu, hu1⟩
  have hu : 0 < u := lt_of_lt_of_le hv hvu
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact neg_nonneg.mpr (Real.log_nonpos hu.le hu1)
  · exact neg_le_neg (Real.log_le_log hv hvu)
  · simpa using Real.exp_log hu
  · simpa using Real.exp_log hv

theorem ratio_enclosure {x z y xL xU zL zU yL yU : ℝ}
    (hxL : 0 < xL) (hzL : 0 < zL) (hyL : 0 ≤ yL)
    (hx : xL ≤ x ∧ x ≤ xU) (hz : zL ≤ z ∧ z ≤ zU)
    (hy : yL ≤ y ∧ y ≤ yU) :
    yL ^ 2 / (xU * zU ^ 2) ≤ ratio x z y ∧
    ratio x z y ≤ yU ^ 2 / (xL * zL ^ 2) := by
  have hxp := lt_of_lt_of_le hxL hx.1
  have hzp := lt_of_lt_of_le hzL hz.1
  have hyp : 0 ≤ y := le_trans hyL hy.1
  have hyl : yL ^ 2 ≤ y ^ 2 := (sq_le_sq₀ hyL hyp).2 hy.1
  have hyu : y ^ 2 ≤ yU ^ 2 := (sq_le_sq₀ hyp (hyp.trans hy.2)).2 hy.2
  have hzl : zL ^ 2 ≤ z ^ 2 := (sq_le_sq₀ hzL.le hzp.le).2 hz.1
  have hzu : z ^ 2 ≤ zU ^ 2 := (sq_le_sq₀ hzp.le (hzp.le.trans hz.2)).2 hz.2
  have hdl : xL * zL ^ 2 ≤ x * z ^ 2 :=
    mul_le_mul hx.1 hzl (sq_nonneg _) hxp.le
  have hdu : x * z ^ 2 ≤ xU * zU ^ 2 :=
    mul_le_mul hx.2 hzu (sq_nonneg _) (le_trans hxp.le hx.2)
  constructor
  · exact div_le_div₀ (sq_nonneg y) hyl (by positivity) hdu
  · exact div_le_div₀ (sq_nonneg yU) hyu (by positivity) hdl

theorem independent_leaf_invariance (x₁₂ x₁₃ x₂₃ y r₁ r₂ r₃ : ℝ)
    (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) (h₃ : r₃ ≠ 0)
    (hx₁₂ : x₁₂ ≠ 0) (hx₁₃ : x₁₃ ≠ 0) (hx₂₃ : x₂₃ ≠ 0) :
    symmetricRatio (r₁ * r₂ * x₁₂) (r₁ * r₃ * x₁₃) (r₂ * r₃ * x₂₃)
      (r₁ * r₂ * r₃ * y) = symmetricRatio x₁₂ x₁₃ x₂₃ y := by
  unfold symmetricRatio
  field_simp [h₁, h₂, h₃, hx₁₂, hx₁₃, hx₂₃]
  <;> ring

theorem time_recovery {a : ℝ} (ha : 0 < a) (t : ℝ) :
    recoverTime a (a * Real.exp (-2 * t)) = t := by
  unfold recoverTime
  rw [mul_div_cancel_left₀ _ (ne_of_gt ha), Real.log_exp]
  ring

/-- Uniform in the number of taxa; no finite-size restriction. The supplied
MRCA-time array has the ordinary clock-pair observation map. -/
theorem all_pairs_recovery {ι : Type*} {a : ℝ} (ha : 0 < a) (τ : ι → ι → ℝ) :
    (fun i j => recoverTime a (a * Real.exp (-2 * τ i j))) = τ := by
  funext i j
  exact time_recovery ha (τ i j)

end
end TripleCalibration
