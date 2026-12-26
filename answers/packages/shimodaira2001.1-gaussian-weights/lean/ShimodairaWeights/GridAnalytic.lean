module

public import ShimodairaWeights.Normal

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators

namespace ShimodairaWeights

theorem cdf_quantile {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ x, normalCDF x = u := by
  obtain ⟨x, _, hx⟩ := isPreconnected_univ.intermediate_value_Ioo (by simp) (by simp)
    normalCDF_continuous.continuousOn normal_atBot normal_atTop hu
  exact ⟨x, hx⟩

private theorem mass_gaussian (h : ℝ) (s : Set ℝ) :
    (gaussianReal h 1).real s = ∫ x in s, gaussianPDFReal h 1 x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral h (by norm_num), ENNReal.toReal_ofReal]
  exact integral_nonneg (gaussianPDFReal_nonneg h 1)

private theorem gaussian_shift_mass_le (h : ℝ) (s : Set ℝ) :
    (gaussianReal h 1).real s ≤ Real.sqrt (standardNormal.real s) * Real.exp (h^2 / 2) := by
  let f := fun x => Real.sqrt (gaussianPDFReal 0 1 x)
  let g := fun x => Real.exp (h * x - h^2 / 2) * f x
  have hF (x : ℝ) : f x ^ 2 = gaussianPDFReal 0 1 x :=
    Real.sq_sqrt (gaussianPDFReal_nonneg _ _ _)
  have hG (x : ℝ) : g x ^ 2 = Real.exp (h ^ 2) * gaussianPDFReal (2 * h) 1 x := by
    dsimp [g]
    rw [mul_pow, hF, ← Real.exp_natCast_mul, gaussian_shift_density (2 * h) x, ← mul_assoc,
      ← Real.exp_add]
    congr 2
    push_cast
    ring
  have hMul (x : ℝ) : f x * g x = gaussianPDFReal h 1 x := by
    rw [gaussian_shift_density h x, ← hF]
    dsimp [g]
    ring
  have hCont : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
  have hCf : Continuous f := hCont.sqrt
  have hCg : Continuous g := by dsimp [g]; fun_prop
  have hLf : MemLp f 2 (volume.restrict s) := by
    apply (memLp_two_iff_integrable_sq hCf.stronglyMeasurable.aestronglyMeasurable).2
    simp_rw [hF]
    exact (integrable_gaussianPDFReal 0 1).restrict
  have hLg : MemLp g 2 (volume.restrict s) := by
    apply (memLp_two_iff_integrable_sq hCg.stronglyMeasurable.aestronglyMeasurable).2
    simp_rw [hG]
    exact ((integrable_gaussianPDFReal (2 * h) 1).const_mul _).restrict
  have hConj : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (f := f) (g := g) hConj
    (Eventually.of_forall fun x => Real.sqrt_nonneg _) (Eventually.of_forall fun x =>
      mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
    (by simpa using hLf) (by simpa using hLg)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, hF, hG, hMul] at hCS
  rw [integral_const_mul, ← mass_gaussian, ← mass_gaussian, ← mass_gaussian] at hCS
  have hMeasure : (gaussianReal (2 * h) 1).real s ≤ 1 := by
    calc
      _ ≤ (gaussianReal (2 * h) 1).real univ := measureReal_mono (subset_univ _)
      _ = 1 := by simp [measureReal_def]
  change (gaussianReal h 1).real s ≤
    Real.sqrt ((gaussianReal 0 1).real s) * Real.exp (h^2 / 2)
  refine hCS.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [Real.exp_half]
  apply Real.sqrt_le_sqrt
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hMeasure (Real.exp_pos (h ^ 2)).le

private theorem quantile_band_mass {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) :
    standardNormal.real {x | u < normalCDF x ∧ normalCDF x ≤ v} = v - u := by
  rcases hv.eq_or_lt with rfl | hv'
  · rcases huv.eq_or_lt with rfl | hu'
    · have hs : {x | (1 : ℝ) < normalCDF x ∧ normalCDF x ≤ 1} = ∅ := by
        ext x
        simp [(normalCDF_lt_one x).not_gt]
      rw [hs]
      simp
    · obtain ⟨a, ha⟩ := cdf_quantile ⟨hu,hu'⟩
      have hs : {x | u < normalCDF x ∧ normalCDF x ≤ 1} = (Iic a)ᶜ := by
        ext x
        rw [Set.mem_ofPred_eq, ← ha, normalCDF_strictMono.lt_iff_lt]
        simp [(normalCDF_lt_one x).le]
      rw [hs, measureReal_compl measurableSet_Iic]
      change standardNormal.real univ - normalCDF a = _
      simp [measureReal_def, ha]
  · obtain ⟨a, ha⟩ := cdf_quantile ⟨hu, huv.trans_lt hv'⟩
    obtain ⟨b, hb⟩ := cdf_quantile ⟨hu.trans_le huv,hv'⟩
    have hs : {x | u < normalCDF x ∧ normalCDF x ≤ v} = Iic b \ Iic a := by
      ext x
      rw [Set.mem_ofPred_eq, ← ha, ← hb, normalCDF_strictMono.lt_iff_lt,
        normalCDF_strictMono.le_iff_le]
      simp [and_comm]
    rw [hs, measureReal_sdiff (Iic_subset_Iic.mpr (normalCDF_strictMono.le_iff_le.mp
      (ha.trans_le (huv.trans_eq hb.symm)))) measurableSet_Iic]
    change normalCDF b - normalCDF a = _
    rw [ha,hb]

theorem shifted_quantile_band_le (h : ℝ) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hv : v ≤ 1) :
    standardNormal.real {x | u < normalCDF (x + h) ∧ normalCDF (x + h) ≤ v} ≤
      Real.sqrt (v - u) * Real.exp (h ^ 2 / 2) := by
  let s : Set ℝ := {x | u < normalCDF x ∧ normalCDF x ≤ v}
  have hs : MeasurableSet s :=
    (measurableSet_lt measurable_const normalCDF_continuous.measurable).inter
      (measurableSet_le normalCDF_continuous.measurable measurable_const)
  have hMap : standardNormal.map (fun x => x + h) = gaussianReal h 1 := by
    simpa [standardNormal] using (gaussianReal_map_add_const (μ := 0) (v := 1) h)
  change standardNormal.real ((fun x => x + h) ⁻¹' s) ≤ _
  rw [measureReal_def, ← Measure.map_apply (by fun_prop) hs, hMap, ← measureReal_def]
  simpa only [s, quantile_band_mass hu huv hv] using gaussian_shift_mass_le h s

theorem marginalRetention_mono {d : ℕ} {law : Measure (Scores d)}
    [IsProbabilityMeasure law] (delta : Scores d) {u v : Scores d} (h : ∀ i, u i ≤ v i) :
    marginalRetention law delta u ≤ marginalRetention law delta v :=
  measureReal_mono fun z hz i => (hz i).trans (h i)

theorem marginal_increment_le {d : ℕ} (law : Measure (Scores d))
    [IsProbabilityMeasure law] (margins : NormalMargins law)
    (delta u v : Scores d) (mesh : ℝ) (hPos : ∀ i, 0 < u i)
    (hOrder : ∀ i, u i ≤ v i) (hHi : ∀ i, v i ≤ 1)
    (hMesh : ∀ i, v i - u i ≤ mesh) :
    marginalRetention law delta v ≤ marginalRetention law delta u +
      Real.sqrt mesh * ∑ i, Real.exp ((delta i)^2 / 2) := by
  let A := fun t : Scores d => {z : Scores d | ∀ i, normalCDF (z i + delta i) ≤ t i}
  let B (i : Fin d) := {z : Scores d |
    u i < normalCDF (z i + delta i) ∧ normalCDF (z i + delta i) ≤ v i}
  have hSub : A v ⊆ A u ∪ ⋃ i, B i := by
    intro z hz
    by_cases h : z ∈ A u
    · exact Or.inl h
    · right
      have h' : ∃ i, u i < normalCDF (z i + delta i) := by
        by_contra! q
        exact h q
      obtain ⟨i, hi⟩ := h'
      exact mem_iUnion.mpr ⟨i, hi, hz i⟩
  change law.real (A v) ≤ law.real (A u) + _
  refine (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans ?_)
  have hBands (i : Fin d) :
      law.real (B i) ≤ Real.sqrt mesh * Real.exp ((delta i)^2 / 2) := by
    let S : Set ℝ := {x |
      u i < normalCDF (x + delta i) ∧ normalCDF (x + delta i) ≤ v i}
    have hC : Continuous (fun x : ℝ => normalCDF (x + delta i)) :=
      normalCDF_continuous.comp (by fun_prop)
    have hS : MeasurableSet S :=
      (measurableSet_lt measurable_const hC.measurable).inter
        (measurableSet_le hC.measurable measurable_const)
    change law.real ((fun z : Scores d => z i) ⁻¹' S) ≤ _
    rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply i) hS, margins i,
      ← measureReal_def]
    exact (shifted_quantile_band_le (delta i) (hPos i) (hOrder i) (hHi i)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hMesh i)) (Real.exp_pos _).le)
  apply add_le_add_right
  refine (measureReal_iUnion_fintype_le B).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hBands i)

theorem risk_increment_le {d : ℕ} (law : Measure (Scores d))
    [IsProbabilityMeasure law] (margins : NormalMargins law)
    (design : Finset (Scores d)) (hne : design.Nonempty) (u v : Scores d)
    (mesh : ℝ) (hPos : ∀ i, 0 < u i) (hOrder : ∀ i, u i ≤ v i)
    (hHi : ∀ i, v i ≤ 1) (hMesh : ∀ i, v i - u i ≤ mesh) :
    designRisk law design v ≤ designRisk law design u + Real.sqrt mesh * gridConstant design := by
  unfold designRisk
  apply csSup_le ((Finset.coe_nonempty.mpr hne).image _)
  rintro r ⟨delta, hd, rfl⟩
  have hd1 : marginalRetention law delta u ≤
      sSup ((fun delta => marginalRetention law delta u) '' (design : Set (Scores d))) :=
    le_csSup (design.finite_toSet.image _).bddAbove ⟨delta, hd, rfl⟩
  have hd2 : (∑ i, Real.exp ((delta i)^2 / 2)) ≤ gridConstant design :=
    le_csSup (design.finite_toSet.image _).bddAbove ⟨delta, hd, rfl⟩
  exact (marginal_increment_le law margins delta u v _ hPos hOrder hHi hMesh).trans
    (add_le_add hd1 (mul_le_mul_of_nonneg_left hd2 (Real.sqrt_nonneg _)))

theorem risk_mono {d : ℕ} (law : Measure (Scores d)) [IsProbabilityMeasure law]
    (design : Finset (Scores d)) (hne : design.Nonempty) {u v : Scores d}
    (hOrder : ∀ i, u i ≤ v i) : designRisk law design u ≤ designRisk law design v := by
  unfold designRisk
  apply csSup_le ((Finset.coe_nonempty.mpr hne).image _)
  rintro r ⟨delta, hd, rfl⟩
  exact (marginalRetention_mono delta hOrder).trans
    (le_csSup (design.finite_toSet.image _).bddAbove ⟨delta, hd, rfl⟩)

end ShimodairaWeights
