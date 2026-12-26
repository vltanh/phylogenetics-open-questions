module

public import ShimodairaWeights.GridAnalytic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace ShimodairaWeights

private theorem small_mesh (cost tolerance : ℝ) (ht : 0 < tolerance) :
    ∃ mesh : ℝ, 0 < mesh ∧ mesh ≤ 1 ∧ Real.sqrt mesh * cost < tolerance := by
  let a := min 1 (tolerance / (|cost| + 1)) / 2
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have haOne : a ≤ 1 := by
    have h : min 1 (tolerance / (|cost| + 1)) ≤ 1 := min_le_left _ _
    dsimp [a]
    linarith
  have hA : a * (|cost| + 1) < tolerance := by
    rw [← lt_div_iff₀ (by positivity : 0 < |cost| + 1)]
    have h := min_le_right (1 : ℝ) (tolerance / (|cost| + 1))
    have hr : 0 < tolerance / (|cost| + 1) := by positivity
    dsimp [a]
    linarith
  refine ⟨a^2, sq_pos_of_pos ha, ?_, ?_⟩
  · nlinarith
  rw [Real.sqrt_sq ha.le]
  exact (mul_le_mul_of_nonneg_left (by linarith [le_abs_self cost]) ha.le).trans_lt hA

private theorem strict_clipping {d : ℕ} (law : Measure (Scores d))
    [IsProbabilityMeasure law] (margins : NormalMargins law)
    (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (design : Finset (Scores d))
    (hne : design.Nonempty) (w : Scores d) (hw : MarginalFeasible law p w)
    (strict : p < marginalRetention law (fun _ => 0) w) (eps : ℝ) (heps : 0 < eps) :
    ∃ v, MarginalFeasible law p v ∧ (∀ i, v i < 1) ∧
      |designRisk law design v - designRisk law design w| < eps := by
  let c := gridConstant design
  let slack := marginalRetention law (fun _ => 0) w - p
  have hSlack : 0 < slack := sub_pos.mpr strict
  obtain ⟨mesh, hPos, hOne, hSmall⟩ :=
    small_mesh (|c| + d) (min eps slack) (lt_min heps hSlack)
  have hRisk : Real.sqrt mesh * c < eps :=
    (mul_le_mul_of_nonneg_left (by dsimp [c]; linarith [le_abs_self c]) (Real.sqrt_nonneg _)).trans_lt
      (hSmall.trans_le (min_le_left _ _))
  have hCoverage : Real.sqrt mesh * (d : ℝ) < slack :=
    (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg c]) (Real.sqrt_nonneg _)).trans_lt
      (hSmall.trans_le (min_le_right _ _))
  let v : Scores d := fun i => (1 - mesh) * w i + mesh * p
  have hLower (i : Fin d) : p ≤ v i := by
    have h := mul_nonneg (sub_nonneg.mpr hOne) (sub_nonneg.mpr ((hw.1 i).1))
    dsimp [v]
    nlinarith
  have hUpper (i : Fin d) : v i ≤ w i := by
    have h := mul_nonneg hPos.le (sub_nonneg.mpr ((hw.1 i).1))
    dsimp [v]
    nlinarith
  have hFinite (i : Fin d) : v i < 1 := by
    have h := mul_pos hPos (sub_pos.mpr hp.2)
    have h' := mul_nonneg (sub_nonneg.mpr hOne) (sub_nonneg.mpr ((hw.1 i).2))
    dsimp [v]
    nlinarith
  have hDiff (i : Fin d) : w i - v i ≤ mesh := by
    have h := mul_nonneg hPos.le (show 0 ≤ 1 - w i + p by linarith [(hw.1 i).2,hp.1])
    dsimp [v]
    nlinarith
  have hLowPos (i : Fin d) := hp.1.trans_le (hLower i)
  have hChange := marginal_increment_le law margins (fun _ => 0) v w mesh hLowPos hUpper
    (fun i => (hw.1 i).2) hDiff
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, Real.exp_zero,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one] at hChange
  have hNewCoverage : p ≤ marginalRetention law (fun _ => 0) v := by
    dsimp [slack] at hCoverage
    linarith
  refine ⟨v, ⟨fun i => ⟨hLower i,(hFinite i).le⟩,hNewCoverage⟩, hFinite, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr (risk_mono law design hne hUpper))]
  have hChangeRisk := risk_increment_le law margins design hne v w mesh hLowPos hUpper
    (fun i => (hw.1 i).2) hDiff
  dsimp [c] at hRisk
  linarith

private theorem strictly_raise_coverage {d : ℕ} (law : Measure (Scores d))
    [IsProbabilityMeasure law]
    (full : ∀ s : Set (Scores d), IsOpen s → s.Nonempty → 0 < law s)
    (p : ℝ) (hp : 0 < p) (u w : Scores d) (hu : MarginalFeasible law p u)
    (hOrder : ∀ i, u i ≤ w i) (hHi : ∀ i, w i ≤ 1) (j : Fin d)
    (hRaise : u j < w j) :
    marginalRetention law (fun _ => 0) u < marginalRetention law (fun _ => 0) w := by
  let A := fun v : Scores d => {z : Scores d | ∀ i, normalCDF (z i) ≤ v i}
  let B := {z : Scores d | (∀ i, normalCDF (z i) < w i) ∧ u j < normalCDF (z j)}
  have hCoord (i : Fin d) : Continuous (fun z : Scores d => normalCDF (z i)) :=
    normalCDF_continuous.comp (continuous_apply i)
  have hOpen : IsOpen B := by
    rw [show B = (⋂ i, {z : Scores d | normalCDF (z i) < w i}) ∩
      {z : Scores d | u j < normalCDF (z j)} from by ext z; simp [B]]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt (hCoord i) continuous_const).inter
      (isOpen_lt continuous_const (hCoord j))
  have hNonempty : B.Nonempty := by
    have hp1 := ((hu.1 j).1.trans_lt hRaise).trans_le (hHi j)
    obtain ⟨a, ha⟩ := cdf_quantile ⟨by linarith, by linarith⟩
      (u := p / 2)
    obtain ⟨b, hb⟩ := cdf_quantile (u := (u j + w j) / 2)
      ⟨by linarith [(hu.1 j).1], by linarith [hHi j]⟩
    classical
    refine ⟨fun i => if i = j then b else a, ?_, ?_⟩
    · intro i
      by_cases h : i = j
      · subst i
        simpa [hb] using (show (u j + w j) / 2 < w j by linarith)
      · simp only [ite_eq_right h, ha]
        exact (show p / 2 < p by linarith).trans_le ((hu.1 i).1.trans (hOrder i))
    · simpa [hb] using (show u j < (u j + w j) / 2 by linarith)
  have hContain : B ⊆ A w \ A u :=
    fun z hz => ⟨fun i => (hz.1 i).le, fun h => (not_le_of_gt hz.2) (h j)⟩
  have hBpos : 0 < law.real B := ENNReal.toReal_pos (full B hOpen hNonempty).ne'
    (measure_ne_top law B)
  have hMeasure : MeasurableSet (A u) := by
    rw [show A u = ⋂ i, {z : Scores d | normalCDF (z i) ≤ u i} from by ext z; simp [A]]
    exact MeasurableSet.iInter fun i => measurableSet_le (hCoord i).measurable measurable_const
  have hDiff := hBpos.trans_le (measureReal_mono hContain)
  have hNested : A u ⊆ A w := fun z hz i => (hz i).trans (hOrder i)
  rw [measureReal_sdiff hNested hMeasure] at hDiff
  simpa only [marginalRetention, add_zero] using sub_pos.mp hDiff

theorem finite_cutoffs_approximate {d : ℕ} (law : Measure (Scores d))
    [IsProbabilityMeasure law] (margins : NormalMargins law)
    (full : ∀ s : Set (Scores d), IsOpen s → s.Nonempty → 0 < law s)
    (p : ℝ) (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) (design : Finset (Scores d))
    (hne : design.Nonempty) (u : Scores d) (h : MarginalFeasible law p u)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ v, MarginalFeasible law p v ∧ (∀ i, v i < 1) ∧
      |designRisk law design v - designRisk law design u| < eps := by
  have hp0 : 0 < p := by linarith [hp.1]
  by_cases hStrict : p < marginalRetention law (fun _ => 0) u
  · exact strict_clipping law margins p ⟨hp0,hp.2⟩ design hne u h hStrict eps heps
  have hTight := le_antisymm h.2 (le_of_not_gt hStrict)
  have hFinite : ∃ j : Fin d, u j < 1 := by
    by_contra! hNone
    have hAll (i : Fin d) : u i = 1 := ((h.1 i).2).antisymm (hNone i)
    have hSet : {z : Scores d | ∀ i, normalCDF (z i + 0) ≤ u i} = univ := by
      ext z
      simp [hAll, fun i : Fin d => (normalCDF_lt_one (z i)).le]
    unfold marginalRetention at hTight
    rw [hSet, measureReal_def, measure_univ, ENNReal.toReal_one] at hTight
    linarith [hp.2]
  obtain ⟨j,hj⟩ := hFinite
  obtain ⟨mesh,hMeshPos,_,hSmall⟩ :=
    small_mesh (gridConstant design) (eps / 2) (by linarith)
  let w : Scores d := fun i => if i = j then min 1 (u j + mesh) else u i
  have hOrder (i : Fin d) : u i ≤ w i := by
    by_cases he : i = j
    · subst i
      simpa [w] using le_min (h.1 j).2 (by linarith : u j ≤ u j + mesh)
    · simp [w,he]
  have hHi (i : Fin d) : w i ≤ 1 := by
    by_cases he : i = j <;> simp [w,he,(h.1 i).2]
  have hDiff (i : Fin d) : w i - u i ≤ mesh := by
    by_cases he : i = j
    · subst i
      simp only [w, ite_eq_left rfl]
      linarith [min_le_right (1 : ℝ) (u j + mesh)]
    · simp [w,he,hMeshPos.le]
  have hRaise : u j < w j := by
    simpa [w] using lt_min hj (by linarith : u j < u j + mesh)
  have hwStrict := hTight.trans_lt (strictly_raise_coverage law full p hp0 u w h
    hOrder hHi j hRaise)
  have hw : MarginalFeasible law p w :=
    ⟨fun i => ⟨((h.1 i).1).trans (hOrder i),hHi i⟩,hwStrict.le⟩
  obtain ⟨v, hv, hvFinite, hV⟩ :=
    strict_clipping law margins p ⟨hp0,hp.2⟩ design hne w hw hwStrict (eps / 2) (by linarith)
  have hIncrement := risk_increment_le law margins design hne u w mesh
    (fun i => hp0.trans_le (h.1 i).1) hOrder hHi hDiff
  have hwRisk : |designRisk law design w - designRisk law design u| < eps / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (risk_mono law design hne hOrder))]
    linarith
  exact ⟨v,hv,hvFinite, (abs_sub_le _ _ _).trans_lt (by linarith)⟩

end ShimodairaWeights
