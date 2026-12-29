module
public import BackboneSplits.Transfer

@[expose] public section
namespace BackboneSplitsProof
open BackboneSplits Finset
variable {α : Type*} [DecidableEq α]
variable {T B : SplitFamily α} {V C s e f : Finset α} {x a : α}
variable {A : α → SplitFamily α}

lemma optional_hull : x ∈ OptionalTaxa V C A e ↔ x ∈ V \ C ∧ Hull (A x) e := by
  rw [OptionalTaxa,mem_filter,both_hull]

lemma optional_hanging (he : e ∈ B)
    (hh : ∀ x ∈ V \ C, EdgeConnected B (A x)) :
    OptionalTaxa V C A e = Hanging V C A e := by
  ext x
  rw [optional_hull,Hanging,mem_filter]
  exact ⟨fun h => ⟨h.1,hh x h.1 e he h.2⟩,fun h => ⟨h.1,.inl h.2⟩⟩

lemma mem_lifts (he : e ⊆ C) (hA : ValidChoices V C B A) :
    s ∈ lifts V C A e ↔ s ⊆ V ∧ s ∩ C = e ∧
      (∀ y ∈ V \ C, y ∈ s → Positive A y e) ∧
      (∀ y ∈ V \ C, y ∉ s → Negative A y e) := by
  simp only [lifts,mem_image,mem_powerset]
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro y hy
      rcases mem_union.mp hy with hy|hy
      · rcases mem_union.mp hy with hy|hy
        · exact hA.1 (he hy)
        · exact (mem_sdiff.mp (mem_filter.mp hy).1).1
      · exact (mem_sdiff.mp (mem_filter.mp (ht hy)).1).1
    · ext y
      constructor
      · rintro h
        obtain ⟨hy,hc⟩ := mem_inter.mp h
        rcases mem_union.mp hy with hy|hy
        · exact (mem_union.mp hy).resolve_right fun hh =>
            (mem_sdiff.mp (mem_filter.mp hh).1).2 hc
        · exact False.elim ((mem_sdiff.mp (mem_filter.mp (ht hy)).1).2 hc)
      exact fun hy => mem_inter.mpr ⟨mem_union_left _ (mem_union_left _ hy),he hy⟩
    · intro y hy h
      rcases mem_union.mp h with h|h
      · have hr := (mem_union.mp h).resolve_left (fun h' => (mem_sdiff.mp hy).2 (he h'))
        obtain ⟨f,hf⟩ := (hA.2 y hy).1
        have hh : f ⊂ e := by_contra fun hn => (mem_filter.mp hr).2 ⟨_,hf,hn⟩
        exact ⟨_,hf,hh.1⟩
      exact (mem_filter.mp (ht h)).2.1
    · intro y hy hn
      by_contra h
      exact hn (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,h⟩)))
  · rintro ⟨hv,hc,hp,hm⟩
    refine ⟨s ∩ OptionalTaxa V C A e,inter_subset_right,?_⟩
    ext y
    constructor
    · intro hy
      rcases mem_union.mp hy with hy|hy
      · rcases mem_union.mp hy with hy|hy
        · rw [← hc] at hy
          exact (mem_inter.mp hy).1
        · obtain ⟨hh,hn⟩ := mem_filter.mp hy
          exact by_contra (fun hn' => hn (hm _ hh hn'))
      exact (mem_inter.mp hy).1
    intro hy
    by_cases h : y ∈ C
    · exact mem_union_left _ (mem_union_left _ (hc ▸ mem_inter.mpr ⟨hy,h⟩))
    have hh := mem_sdiff.mpr ⟨hv hy,h⟩
    by_cases hn : Negative A y e
    · exact mem_union_right _ (mem_inter.mpr ⟨hy,mem_filter.mpr ⟨hh,hp _ hh hy,hn⟩⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hh,hn⟩))

lemma computed_candidates (hB : Binary C a B) (hA : ValidChoices V C B A) :
    enumerate V C B A = candidates V C B A := by
  ext s
  rw [enumerate,mem_union,mem_biUnion,mem_biUnion,candidate_mem]
  constructor
  · rintro (⟨e,he,hs⟩|⟨e,he,hs⟩)
    · obtain ⟨hsub,hc,h⟩ := (mem_lifts (binary_sub hB he) hA).mp hs
      have hn : (s ∩ C).Nonempty := hc.symm ▸ binary_nonempty hB he
      exact ⟨hsub,hn.mono inter_subset_left,_,he,.inl ⟨hc,h⟩⟩
    obtain ⟨hn,hs'⟩ := mem_erase.mp hs
    have ht := mem_powerset.mp hs'
    exact ⟨fun _ hy => (mem_sdiff.mp (mem_filter.mp (ht hy)).1).1,
      ne_empty_iff_nonempty.mp hn,_,he,.inr ht⟩
  · rintro ⟨hv,hn,e,he,h|h⟩
    · exact .inl ⟨_,he,(mem_lifts (binary_sub hB he) hA).mpr ⟨hv,h⟩⟩
    exact .inr ⟨_,he,mem_erase.mpr ⟨hn.ne_empty,mem_powerset.mpr h⟩⟩

lemma lifts_card (he : e ⊆ C) (V : Finset α) (A : α → SplitFamily α) :
    (lifts V C A e).card = 2^(OptionalTaxa V C A e).card := by
  let O := OptionalTaxa V C A e
  have inv (t : Finset α) (ht : t ∈ O.powerset) : (e ∪ required V C A e ∪ t) ∩ O = t := by
    ext y
    constructor
    · intro h
      obtain ⟨hy,ho⟩ := mem_inter.mp h
      obtain ⟨hvc,_,hn⟩ := mem_filter.mp ho
      exact (mem_union.mp hy).resolve_left (fun h =>
        ((mem_union.mp h).elim (fun hy' => (mem_sdiff.mp hvc).2 (he hy'))
          (fun hr => (mem_filter.mp hr).2 hn)))
    exact fun h => mem_inter.mpr ⟨mem_union_right _ h,mem_powerset.mp ht h⟩
  unfold lifts
  rw [card_image_iff.mpr,card_powerset]
  intro s hs t ht h
  rw [← inv _ hs,← inv _ ht]
  exact congrArg (· ∩ O) h

lemma twigs_card (V C : Finset α) (A : α → SplitFamily α) (e : Finset α) :
    (twigs V C A e).card = 2^(Hanging V C A e).card - 1 := by
  rw [twigs,card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset]

lemma candidate_count (hB : Binary C a B) (hA : ValidChoices V C B A) :
    (candidates V C B A).card = (∑ e ∈ B, 2^(OptionalTaxa V C A e).card) +
      (B.biUnion (twigs V C A)).card := by
  rw [← computed_candidates hB hA,enumerate,card_union_of_disjoint,card_biUnion]
  · congr 1
    exact sum_congr rfl (fun _ he => lifts_card (binary_sub hB he) V A)
  · intro e he f hf hne
    refine disjoint_left.mpr fun s hse hsf => hne ?_
    exact ((mem_lifts (binary_sub hB he) hA).mp hse).2.1.symm.trans
      ((mem_lifts (binary_sub hB hf) hA).mp hsf).2.1
  · apply disjoint_left.mpr
    intro s hs ht
    obtain ⟨e,he,hse⟩ := mem_biUnion.mp hs
    obtain ⟨_,_,hsf⟩ := mem_biUnion.mp ht
    have h := ((mem_lifts (binary_sub hB he) hA).mp hse).2.1
    have he0 := twig_empty (mem_powerset.mp (mem_erase.mp hsf).2)
    exact (binary_nonempty hB he).ne_empty (h.symm.trans he0)

lemma local_bound (hB : Binary C a B) (hA : ValidChoices V C B A)
    (he : e ∈ B) : 2^(OptionalTaxa V C A e).card ≤ (candidates V C B A).card := by
  rw [← lifts_card (binary_sub hB he), ← computed_candidates hB hA]
  exact card_le_card (fun _ hs => mem_union_left _ (mem_biUnion.mpr ⟨_,he,hs⟩))

lemma fine_bound (hB : Binary C a B) (hA : ValidChoices V C B A) :
    (candidates V C B A).card ≤ ∑ e ∈ B, (2^((OptionalTaxa V C A e).card+1)-1) := by
  rw [candidate_count hB hA]
  apply (Nat.add_le_add_left (card_biUnion_le : (B.biUnion (twigs V C A)).card ≤ _) _).trans
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have hs : Hanging V C A e ⊆ OptionalTaxa V C A e := by
    intro y hy
    obtain ⟨h,h'⟩ := mem_filter.mp hy
    exact optional_hull.mpr ⟨h,.inl h'⟩
  rw [twigs_card,pow_succ]
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_card hs)
  omega

end BackboneSplitsProof
