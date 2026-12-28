module

public import SparseSeptet.BlockDefs
public import SparseSeptet.Full

@[expose] public section

namespace SparseSeptet

theorem dense_alignment {α : Type*} [DecidableEq α] (U A B : Finset α)
    (ha : A ⊆ U) (hb : B ⊆ U) (hA : A.card = 3) (hB : B.card = 3)
    (hd : Disjoint A B) :
    (U.powersetCard 3).filter (binarySupport A B) = {A, B} ∧
    ((U.powersetCard 3).filter (binarySupport A B)).card = 2 := by
  have hne : A ≠ B := by
    rintro rfl
    have hh := disjoint_self.mp hd
    simp [hh] at hA
  have h : (U.powersetCard 3).filter (binarySupport A B) = {A, B} := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_powersetCard, binarySupport,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hc⟩, h | h⟩
      · exact Or.inl (Finset.eq_of_subset_of_card_le h.1 (by omega)).symm
      · exact Or.inr (Finset.eq_of_subset_of_card_le h.1 (by omega)).symm
    · rintro (rfl | rfl)
      · exact ⟨⟨ha, hA⟩, Or.inl ⟨Finset.Subset.refl _, hd.symm⟩⟩
      · exact ⟨⟨hb, hB⟩, Or.inr ⟨Finset.Subset.refl _, hd⟩⟩
  exact ⟨h, by simp [h, hne]⟩

private lemma from_triple {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D)
    (U H A B : Finset α) (hAB : Disjoint A B) (hU : A ∪ B = U)
    (hA : 4 ≤ A.card) (hB : 4 ≤ B.card) (hpos : 0 < balancedWeight f A B)
    (hh : 3 ≤ (H ∩ A).card) :
    ∃ c ∈ seedPool U H, 0 < f c.1 c.2 ∧ decodeSide f U c.1 c.2 = A := by
  obtain ⟨T, ht, h3⟩ := Finset.exists_subset_card_eq hh
  have hTA := ht.trans (Finset.inter_subset_right (s₁ := H) (s₂ := A))
  obtain ⟨D, hd, h4, he⟩ := right_minimum_witness f T B hB
  have hDU : D ⊆ U \ T := by
    intro x hx
    rw [← hU]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (hd hx),
      fun h => Finset.disjoint_left.mp hAB (hTA h) (hd hx)⟩
  refine ⟨(T,D), ?_, positive_certificate_weight f hf A B T D hA hTA h3 hd h4 hpos, ?_⟩
  · refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr
      ⟨ht.trans (Finset.inter_subset_left), h3⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨D, Finset.mem_powersetCard.mpr ⟨hDU,h4⟩, rfl⟩
  · apply full_split_decoder f U A B T D hAB hU hTA h3 hd h4 _ hpos
    intro E hE hE4
    rw [← he]
    exact right_minimum_le f T E B hE hE4

theorem seed_coverage {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D)
    (U H : Finset α) (r : α) (hh : H ⊆ U) (h5 : H.card = 5) :
    positiveBalancedSides f U r ⊆ seedOutput f U H r := by
  intro A hA
  obtain ⟨hau, hr, ha, hb, hp⟩ := Finset.mem_filter.mp hA
  have hu := Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hau)
  have hd : Disjoint A (U \ A) := Finset.disjoint_left.mpr
    fun _ h j => (Finset.mem_sdiff.mp j).2 h
  by_cases hhA : 3 ≤ (H ∩ A).card
  · obtain ⟨c, hc, hf', he⟩ := from_triple f hf U H A (U \ A) hd hu ha hb hp hhA
    exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hf'⟩, by simp [orient, he, hr]⟩
  · have hcover : H ⊆ (H ∩ A) ∪ (H ∩ (U \ A)) := by
      intro x hx
      by_cases h : x ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨hx, Finset.mem_sdiff.mpr ⟨hh hx,h⟩⟩)
    have hhB : 3 ≤ (H ∩ (U \ A)).card := by
      have ht := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
      omega
    have hp' : 0 < balancedWeight f (U \ A) A := by
      simpa only [balancedWeight, fullGaps, Finset.union_comm] using hp
    obtain ⟨c,hc,hf',he⟩ := from_triple f hf U H (U \ A) A hd.symm
      ((Finset.union_comm _ _).trans hu) hb ha hp' hhB
    refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hf'⟩, ?_⟩
    rw [he, orient, ite_eq_right (fun h => (Finset.mem_sdiff.mp h).2 hr)]
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hau)

theorem seed_count {α : Type*} [DecidableEq α] (U H : Finset α)
    (hh : H ⊆ U) (h5 : H.card = 5) :
    (seedPool U H).card ≤ 10 * (U.card - 3).choose 4 := by
  unfold seedPool
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ (H.powersetCard 3).sum (fun _ => (U.card - 3).choose 4) := by
      apply Finset.sum_le_sum
      intro T ht
      obtain ⟨htH, h3⟩ := Finset.mem_powersetCard.mp ht
      apply Finset.card_image_le.trans
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (htH.trans hh), h3]
    _ = _ := by simp [Finset.card_powersetCard, h5, show Nat.choose 5 3 = 10 by decide]

theorem improved_count {α : Type*} [DecidableEq α] (f : SeptetTable α)
    (hf : ∀ T D, 0 ≤ f T D) (U H : Finset α) (r : α) (hh : H ⊆ U) (h5 : H.card = 5) :
    (positiveBalancedSides f U r).card ≤ 10 * (U.card - 3).choose 4 := by
  apply (Finset.card_le_card (seed_coverage f hf U H r hh h5)).trans
  unfold seedOutput
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (seed_count U H hh h5))

end SparseSeptet
