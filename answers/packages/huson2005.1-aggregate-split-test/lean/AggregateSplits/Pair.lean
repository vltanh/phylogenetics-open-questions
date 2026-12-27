module

public import AggregateSplits.Normal

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

theorem cdf_range (u : ℝ) : 0 ≤ normalCDF u ∧ normalCDF u ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

theorem cdf_mono : Monotone normalCDF :=
  fun _ _ h => measureReal_mono (Set.Iic_subset_Iic.mpr h)

theorem normal_tail (u : ℝ) : prob stdNormal (Set.Ioi u) = 1 - normalCDF u := by
  rw [← Set.compl_Iic]
  exact probReal_compl_eq_one_sub measurableSet_Iic

theorem max_cdf (ι : Type*) [Fintype ι] (u : ℝ) :
    prob (gaussianScores ι) {z | ∀ i, z i ≤ u} = (normalCDF u)^(Fintype.card ι) := by
  have h := rectangle (fun _ : ι => Set.Iic u)
  rw [prod_const, card_univ] at h
  exact h

omit [DecidableEq E] in
theorem single_exceedance (i : E) (u : ℝ) :
    prob (gaussianScores E) {z | u < z i ∧ ∀ j, j ≠ i → z j ≤ u} =
      (1-normalCDF u) * normalCDF u ^ (Fintype.card E - 1) := by
  let A := fun j : E => if j = i then Set.Ioi u else Set.Iic u
  have he : {z : E → ℝ | u < z i ∧ ∀ j, j ≠ i → z j ≤ u} =
      {z | ∀ j, z j ∈ A j} := by
    ext z
    constructor
    · intro h j
      by_cases e : j = i
      · simpa [A, e] using h.1
      · simpa [A, e] using h.2 _ e
    · intro h
      exact ⟨by simpa [A] using h i, fun j hj => by simpa [A, hj] using h j⟩
  rw [he, rectangle, ← mul_prod_erase _ _ (mem_univ i)]
  have hp : ∏ j ∈ univ.erase i, prob stdNormal (A j) = ∏ _ ∈ univ.erase i, normalCDF u := by
    refine prod_congr rfl fun j hj => ?_
    simp only [A, ite_eq_right (mem_erase.mp hj).1]
    rfl
  rw [hp, prod_const, card_erase_of_mem (mem_univ i), card_univ]
  simp [A, normal_tail]

theorem at_least_two {E : Type*} [Fintype E] (crosses : E → E → Prop) (u τ : ℝ) :
    prob (gaussianScores E) {z | pairEvent crosses u (fun e => z e + τ)} ≤
      1 - (normalCDF (u-τ) ^ Fintype.card E + Fintype.card E *
        ((1 - normalCDF (u-τ)) * normalCDF (u-τ) ^ (Fintype.card E - 1))) := by
  let B := {z : E → ℝ | ∀ i, z i ≤ u-τ}
  let A := fun i => {z : E → ℝ | u-τ < z i ∧ ∀ j, j ≠ i → z j ≤ u-τ}
  have mB : MeasurableSet B := by
    simp only [B, Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const
  have mA (i) : MeasurableSet (A i) := by
    change MeasurableSet ({z : E → ℝ | u-τ < z i} ∩ {z | ∀ j, j ≠ i → z j ≤ u-τ})
    apply MeasurableSet.inter (measurableSet_lt measurable_const (by fun_prop))
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (by fun_prop) measurable_const
  have hA : Pairwise (Function.onFun Disjoint A) := by
    intro i j h
    exact Set.disjoint_left.mpr fun _ hi hj => hi.1.not_ge (hj.2 _ h)
  have hB : Disjoint B (⋃ i, A i) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hw
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw
    exact hi.1.not_ge (hz i)
  have hs : {z : E → ℝ | pairEvent crosses u (fun e => z e + τ)} ⊆ (B ∪ ⋃ i, A i)ᶜ := by
    rintro z ⟨i,j,h,_,hi,hj⟩ (hb|ha)
    · exact (not_lt_of_ge (hb i)) (by linarith)
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
    by_cases he : i = k
    · exact (not_lt_of_ge (hk.2 j (by exact fun hj => h (he.trans hj.symm)))) (by linarith)
    · exact (not_lt_of_ge (hk.2 i he)) (by linarith)
  refine (measureReal_mono (μ := gaussianScores E) hs).trans_eq ?_
  rw [probReal_compl_eq_one_sub (mB.union (MeasurableSet.iUnion mA)),
    measureReal_union hB (MeasurableSet.iUnion mA), measureReal_iUnion_fintype hA mA]
  have h0 : (gaussianScores E).real B = (normalCDF (u-τ))^(Fintype.card E) := max_cdf E _
  have h1 (i) : (gaussianScores E).real (A i) =
      (1-normalCDF (u-τ)) * normalCDF (u-τ) ^ (Fintype.card E - 1) := single_exceedance i _
  simp_rw [h0, h1, sum_const, card_univ, nsmul_eq_mul]

theorem off_exceedance (S : Finset E) (u : ℝ) :
    prob (gaussianScores E) {z | ∃ i ∉ S, u < z i} =
      1 - normalCDF u ^ (Fintype.card E - S.card) := by
  let T := univ \ S
  let A := {z : T → ℝ | ∀ i, z i ≤ u}
  have hm : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const
  have he : {z : E → ℝ | ∃ i ∉ S, u < z i} =
      (fun (z : E → ℝ) (i : T) => z i.val) ⁻¹' Aᶜ := by
    ext z
    simp [A, T]
  rw [he, prob, (restrict_scores _ Subtype.val_injective).measure_preimage
    hm.compl.nullMeasurableSet]
  change (gaussianScores T).real Aᶜ = _
  have hx : (gaussianScores T).real A = _ := max_cdf T u
  rw [probReal_compl_eq_one_sub hm, hx, Fintype.card_coe, card_sdiff_of_subset
    (subset_univ _), card_univ]

theorem pair_size {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (hne : family.Nonempty) (s : ℕ) (hu : UniformCard family s)
    (crosses : E → E → Prop)
    (free : ∀ S ∈ family, ∀ i ∈ S, ∀ j ∈ S, ¬crosses i j)
    (maximal : ∀ S ∈ family, ∀ i ∉ S, ∃ j ∈ S, crosses i j) (u : ℝ) :
    sSup {r | ∃ μ : E → ℝ, NullSignal family μ ∧
        prob (gaussianScores E) {z | pairEvent crosses u (fun i => μ i + z i)} = r} =
      1 - normalCDF u ^ (Fintype.card E - s) := by
  let A := {r | ∃ μ : E → ℝ, NullSignal family μ ∧
    prob (gaussianScores E) {z | pairEvent crosses u (fun i => μ i + z i)} = r}
  obtain ⟨S, hs⟩ := hne
  have ha : A.Nonempty := ⟨_, _, fill_null hs 0, rfl⟩
  have ba : BddAbove A := by
    refine ⟨1, ?_⟩
    rintro _ ⟨_, _, rfl⟩
    exact measureReal_le_one
  change sSup A = _
  apply le_antisymm
  · apply csSup_le ha
    rintro _ ⟨μ, ⟨_, T, ht, ho⟩, rfl⟩
    rw [← hu _ ht, ← off_exceedance T u]
    refine measureReal_mono ?_
    rintro z ⟨i,j,_,hc,hi,hj⟩
    by_cases he : i ∈ T
    · have hn : j ∉ T := fun hj' => free _ ht _ he _ hj' hc
      exact ⟨j, hn, by simpa [ho _ hn] using hj⟩
    exact ⟨i, he, by simpa [ho _ he] using hi⟩
  · let B := fun m : ℕ => {z : E → ℝ | pairEvent crosses u (fun i => fill S m i + z i)}
    have hm : Monotone B := by
      intro m n hmn z hz
      obtain ⟨i,j,he,hc,hi,hj⟩ := hz
      have h (e : E) : fill S m e + z e ≤ fill S n e + z e := by
        unfold fill
        split <;> simp [hmn]
      exact ⟨i,j,he,hc,hi.trans_le (h i), hj.trans_le (h j)⟩
    have hx : {z : E → ℝ | ∃ i ∉ S, u < z i} ⊆ ⋃ m, B m := by
      rintro z ⟨i, hi, hu⟩
      obtain ⟨j,hj,hc⟩ := maximal S hs _ hi
      obtain ⟨m, hm⟩ := exists_nat_gt (u - z j)
      exact Set.mem_iUnion.mpr ⟨m, i, j, fun h => hi (h.symm ▸ hj), hc,
        by simpa [fill, hi], by simpa [fill, hj] using sub_lt_iff_lt_add.mp hm⟩
    rw [← hu _ hs, ← off_exceedance S u]
    refine (measureReal_mono (μ := gaussianScores E) hx).trans ?_
    rw [measureReal_def, hm.measure_iUnion, ENNReal.toReal_iSup (fun _ => measure_ne_top _ _)]
    exact ciSup_le fun m => le_csSup ba ⟨_, fill_null hs m, rfl⟩

end AggregateSplits
