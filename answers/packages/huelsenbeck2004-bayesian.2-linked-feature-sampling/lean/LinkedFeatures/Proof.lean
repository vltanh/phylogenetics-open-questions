module

public import LinkedFeatures.Model

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace LinkedFeatures

private theorem accepted_likelihood (old new : ℝ) (ho : 0 ≤ old) (hn : 0 ≤ new) :
    old * acceptance old new = min old new := by
  by_cases hz : old = 0
  · subst old
    simp [min_eq_left hn]
  have hp : 0 < old := lt_of_le_of_ne ho (Ne.symm hz)
  rw [acceptance, ite_eq_right hz]
  by_cases h : new ≤ old
  · rw [min_eq_right ((div_le_one hp).mpr h), min_eq_right h]
    field_simp
  · have h' : old ≤ new := le_of_not_ge h
    rw [min_eq_left ((one_le_div hp).mpr h'), min_eq_left h', mul_one]

theorem conditional_reversibility {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) [IsProbabilityMeasure prior] (L : Θ → ℝ)
    (_hL : Measurable L) (hpos : ∀ x, 0 ≤ L x) :
    Measure.map Prod.swap (acceptedFlux prior L) = acceptedFlux prior L := by
  let density (p : Θ × Θ) := ENNReal.ofReal (L p.1 * acceptance (L p.1) (L p.2))
  have hswap (p : Θ × Θ) : density p.swap = density p := by
    simp only [density, Prod.fst_swap, Prod.snd_swap, accepted_likelihood _ _ (hpos _) (hpos _)]
    rw [min_comm]
  change Measure.map Prod.swap ((prior.prod prior).withDensity density) =
    (prior.prod prior).withDensity density
  ext s hs
  rw [Measure.map_apply measurable_swap hs, withDensity_apply _ (measurable_swap hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_swap hs), ← lintegral_indicator hs]
  calc
    _ = ∫⁻ p, (s.indicator density) p.swap ∂(prior.prod prior) := by
      apply lintegral_congr
      intro p
      by_cases hp : p.swap ∈ s <;> simp [Set.indicator, hp, hswap p]
    _ = _ := lintegral_prod_swap (s.indicator density)

theorem full_refresh_minorization {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) [IsProbabilityMeasure prior] (L : Θ → ℝ)
    (_hL : Measurable L) (bound : ℝ) (hbound : 0 < bound)
    (range : ∀ x, 0 ≤ L x ∧ L x ≤ bound) (x : Θ) (hx : 0 < L x) :
    prior.withDensity (fun y => ENNReal.ofReal (L y / bound)) ≤ acceptedFrom prior L x := by
  apply withDensity_mono
  filter_upwards [] with y
  apply ENNReal.ofReal_le_ofReal
  rw [acceptance, ite_eq_right (ne_of_gt hx)]
  exact le_min ((div_le_one hbound).mpr (range y).2)
    (div_le_div_of_nonneg_left (range y).1 hx (range x).2)

theorem mem_partitions {α : Type*} [DecidableEq α] {S : Finset α}
    {P : Finset (Finset α)} : P ∈ partitions S ↔ IsPartition S P := by
  classical
  unfold partitions
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨fun B hB => Finset.mem_powerset.mpr (h.1 B hB).2, h⟩⟩

private theorem partition_erase {α : Type*} [DecidableEq α] {S B : Finset α}
    {P : Finset (Finset α)} (hP : IsPartition S P) (hB : B ∈ P) :
    IsPartition (S \ B) (P.erase B) := by
  rcases hP with ⟨hparts, hdisjoint, hcover⟩
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨hne, hc⟩ := Finset.mem_erase.mp hC
    obtain ⟨hn, hs⟩ := hparts C hc
    exact ⟨hn, fun x hx => Finset.mem_sdiff.mpr
      ⟨hs hx, fun hxb => Finset.disjoint_left.mp (hdisjoint C hc B hB hne) hx hxb⟩⟩
  · intro C hC D hD hne
    exact hdisjoint C (Finset.mem_of_mem_erase hC) D (Finset.mem_of_mem_erase hD) hne
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_sdiff, id_eq]
    constructor
    · rintro ⟨C, ⟨hne, hc⟩, hx⟩
      exact ⟨(hparts C hc).2 hx,
        fun hxb => Finset.disjoint_left.mp (hdisjoint C hc B hB hne) hx hxb⟩
    · rintro ⟨hx, hxb⟩
      rw [← hcover, Finset.mem_biUnion] at hx
      obtain ⟨C, hc, hx⟩ := hx
      exact ⟨C, ⟨by rintro rfl; exact hxb hx, hc⟩, hx⟩

private theorem partition_insert {α : Type*} [DecidableEq α] {S B : Finset α}
    {P : Finset (Finset α)} (hB : B.Nonempty) (hsub : B ⊆ S)
    (hP : IsPartition (S \ B) P) : IsPartition S (insert B P) := by
  rcases hP with ⟨hparts, hdisjoint, hcover⟩
  have hsep (C : Finset α) (hC : C ∈ P) : Disjoint C B :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp ((hparts C hC).2 hx)).2 hy
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact ⟨hB, hsub⟩
    · exact ⟨(hparts C hC).1, fun x hx => (Finset.mem_sdiff.mp ((hparts C hC).2 hx)).1⟩
  · intro C hC D hD hne
    rcases Finset.mem_insert.mp hC with rfl | hC
    · rcases Finset.mem_insert.mp hD with rfl | hD
      · exact (hne rfl).elim
      · exact (hsep D hD).symm
    · rcases Finset.mem_insert.mp hD with hDB | hD
      · subst D
        exact hsep C hC
      · exact hdisjoint C hC D hD hne
  · rw [Finset.biUnion_insert, id_eq, hcover, Finset.union_comm,
      Finset.sdiff_union_of_subset hsub]

private theorem block_notMem_complement {α : Type*} [DecidableEq α] {S B : Finset α}
    {P : Finset (Finset α)} (hB : B.Nonempty) (hP : IsPartition (S \ B) P) : B ∉ P := by
  intro hm
  obtain ⟨x, hx⟩ := hB
  exact (Finset.mem_sdiff.mp ((hP.1 B hm).2 hx)).2 hx

theorem block_probability {α : Type*} [DecidableEq α] (w : Finset α → ℝ)
    (S B : Finset α) (hB : B.Nonempty) (sub : B ⊆ S) :
    chosenBlockMass w S B = w B * normalizer w (S \ B) := by
  classical
  unfold chosenBlockMass normalizer
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun P _ => insert B P) ?_ ?_ ?_ ?_
  · intro P hP
    exact Finset.mem_filter.mpr ⟨mem_partitions.mpr (partition_insert hB sub
      (mem_partitions.mp hP)), Finset.mem_insert_self _ _⟩
  · intro P hP Q hQ e
    simpa [Finset.erase_insert (block_notMem_complement hB (mem_partitions.mp hP)),
      Finset.erase_insert (block_notMem_complement hB (mem_partitions.mp hQ))]
      using congrArg (fun Z => Z.erase B) e
  · intro P hP
    obtain ⟨hP, hb⟩ := Finset.mem_filter.mp hP
    exact ⟨P.erase B, mem_partitions.mpr (partition_erase (mem_partitions.mp hP) hb),
      Finset.insert_erase hb⟩
  · intro P hP
    unfold partitionWeight
    rw [Finset.prod_insert (block_notMem_complement hB (mem_partitions.mp hP))]

theorem sharing_probability {α : Type*} [DecidableEq α] (w : Finset α → ℝ)
    (S R : Finset α) (hR : R.Nonempty) (_sub : R ⊆ S) :
    sharingMass w S R =
      ∑ B ∈ S.powerset.filter (fun B => R ⊆ B), w B * normalizer w (S \ B) := by
  classical
  have hs : ∀ B ∈ S.powerset.filter (fun B => R ⊆ B),
      w B * normalizer w (S \ B) = chosenBlockMass w S B := by
    intro B hB
    obtain ⟨hsub, hRB⟩ := Finset.mem_filter.mp hB
    exact (block_probability w S B (hR.mono hRB) (Finset.mem_powerset.mp hsub)).symm
  rw [Finset.sum_congr rfl hs]
  unfold sharingMass chosenBlockMass
  simp only [Finset.sum_filter]
  have hsum (B : Finset α) :
      (if R ⊆ B then ∑ P ∈ partitions S, (if B ∈ P then partitionWeight w P else 0) else 0) =
        ∑ P ∈ partitions S, (if R ⊆ B then if B ∈ P then partitionWeight w P else 0 else 0) := by
    by_cases h : R ⊆ B <;> simp [h]
  simp_rw [hsum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P hP
  have hp := mem_partitions.mp hP
  by_cases hex : ∃ B ∈ P, R ⊆ B
  · obtain ⟨B, hBP, hRB⟩ := hex
    rw [ite_eq_left ⟨B, hBP, hRB⟩, Finset.sum_eq_single B]
    · simp [hRB, hBP]
    · intro C _ hne
      by_cases hCP : C ∈ P
      · have hRC : ¬R ⊆ C := by
          intro hRC
          obtain ⟨x, hx⟩ := hR
          exact Finset.disjoint_left.mp (hp.2.1 C hCP B hBP hne) (hRC hx) (hRB hx)
        simp [hRC]
      · simp [hCP]
    · intro hB
      exact (hB (Finset.mem_powerset.mpr (hp.1 B hBP).2)).elim
  · rw [ite_eq_right hex]
    symm
    apply Finset.sum_eq_zero
    intro B _
    by_cases hRB : R ⊆ B
    · have hBP : B ∉ P := fun h => hex ⟨B, h, hRB⟩
      simp [hRB, hBP]
    · simp [hRB]

end LinkedFeatures
