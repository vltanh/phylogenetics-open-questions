module
public import CharacterObstructions.Defs

public section

noncomputable section

open scoped Classical
open Finset
namespace CharacterObstructions

variable {α : Type*} [DecidableEq α]

private theorem state_subset {X : Finset α} {c : Char α}
    (valid : isChar X c) {A : Finset α} (hA : A ∈ c) : A ⊆ X := by
  intro x hx
  rw [← valid.1]
  exact mem_biUnion.mpr ⟨A, hA, hx⟩

private theorem state_index {X : Finset α} {c I : Char α}
    (valid : isChar X c) (hI : I ⊆ c) {A : Finset α} (hA : A ∈ c) {x : α} (hx : x ∈ A) :
    x ∈ I.biUnion id ↔ A ∈ I := by
  constructor
  · intro h
    obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp h
    have equal : A = B := by
      by_contra diff
      exact (Finset.disjoint_left.mp (valid.2.2 A hA B (hI hB) diff)) hx hxB
    simpa [equal] using hB
  · intro h
    exact mem_biUnion.mpr ⟨A, h, hx⟩

private theorem state_union_complement {X : Finset α} {c I : Char α}
    (valid : isChar X c) (hI : I ⊆ c) : (c \ I).biUnion id = X \ I.biUnion id := by
  ext x
  by_cases hx : x ∈ X
  · have cover : x ∈ c.biUnion id := by simpa only [valid.1] using hx
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp cover
    rw [state_index valid sdiff_subset hA hxA]
    simp only [mem_sdiff, hA, hx, true_and, state_index valid hI hA hxA]
  · have hout : x ∉ (c \ I).biUnion id := by
      intro h
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp h
      exact hx (state_subset valid (mem_sdiff.mp hA).1 hxA)
    simp [hout, hx]

private theorem split_complement {X A : Finset α} (sub : A ⊆ X) :
    split X (X \ A) = split X A := by
  unfold split
  rw [Finset.sdiff_sdiff_eq_self sub]
  exact pair_comm _ _

theorem factor_count (X : Finset α) (c : Char α) (hc : isChar X c) (h : c.Nonempty) :
    (factors X c).card = 2^(c.card-1)-1 := by
  obtain ⟨anchor, ha⟩ := h
  obtain ⟨x, hx⟩ := hc.2.1 anchor ha
  let anchored := (c.erase anchor).powerset.erase ∅
  have in_anchored (I : Char α) : I ∈ anchored ↔ I ⊆ c ∧ anchor ∉ I ∧ I.Nonempty := by
    simp only [anchored, mem_erase, mem_powerset, ← ne_empty_iff_nonempty]
    constructor
    · rintro ⟨ne, sub⟩
      exact ⟨sub.trans (erase_subset anchor c), fun h ↦ (mem_erase.mp (sub h)).1 rfl, ne⟩
    · rintro ⟨sub, notAnchor, ne⟩
      exact ⟨ne, fun A hA ↦ mem_erase.mpr ⟨fun eq ↦ notAnchor (eq ▸ hA), sub hA⟩⟩
  let encode (I : Char α) := split X (I.biUnion id)
  have encode_all : factors X c = anchored.image encode := by
    ext b
    constructor
    · intro hb
      obtain ⟨I, hI, rfl⟩ := mem_image.mp hb
      obtain ⟨subset, nonempty, proper⟩ := by
        simpa only [mem_filter, mem_powerset] using hI
      by_cases hin : anchor ∈ I
      · refine mem_image.mpr ⟨c \ I, (in_anchored _).mpr ⟨sdiff_subset, ?_, ?_⟩, ?_⟩
        · simp [hin]
        · exact sdiff_nonempty.mpr (fun reverse ↦ proper (Subset.antisymm subset reverse))
        · unfold encode
          rw [state_union_complement hc subset]
          exact split_complement (by
            intro y hy
            obtain ⟨A, hA, hyA⟩ := mem_biUnion.mp hy
            exact state_subset hc (subset hA) hyA)
      · exact mem_image.mpr ⟨I, (in_anchored I).mpr ⟨subset, hin, nonempty⟩, rfl⟩
    · intro hb
      obtain ⟨I, hI, rfl⟩ := mem_image.mp hb
      obtain ⟨subset, hnot, he⟩ := (in_anchored I).mp hI
      exact mem_image.mpr ⟨I, mem_filter.mpr ⟨mem_powerset.mpr subset, he,
        fun eq ↦ hnot (eq.symm ▸ ha)⟩, rfl⟩
  have inj : Set.InjOn encode (↑anchored : Set (Char α)) := by
    intro I hI J hJ eq
    obtain ⟨iSub, iNot, _⟩ := (in_anchored I).mp hI
    obtain ⟨jSub, jNot, _⟩ := (in_anchored J).mp hJ
    have noI : x ∉ I.biUnion id := fun h ↦ iNot ((state_index hc iSub ha hx).mp h)
    have noJ : x ∉ J.biUnion id := fun h ↦ jNot ((state_index hc jSub ha hx).mp h)
    have sameSide : I.biUnion id = J.biUnion id := by
      have member : I.biUnion id ∈ encode J := by rw [← eq]; simp [encode, split]
      rcases mem_insert.mp member with same | complement
      · exact same
      · have hmem : x ∈ I.biUnion id := by
          rw [mem_singleton.mp complement]
          exact mem_sdiff.mpr ⟨state_subset hc ha hx, noJ⟩
        exact (noI hmem).elim
    ext A
    by_cases hA : A ∈ c
    · obtain ⟨y, hy⟩ := hc.2.1 A hA
      rw [← state_index hc iSub hA hy, ← state_index hc jSub hA hy, sameSide]
    · exact iff_of_false (fun h ↦ hA (iSub h)) (fun h ↦ hA (jSub h))
  rw [encode_all, card_image_of_injOn inj]
  unfold anchored
  rw [card_erase_of_mem (empty_mem_powerset _), card_powerset, card_erase_of_mem ha]

/-- Every factor is a full binary character on the original taxon set. -/
theorem factor_is_binary {X : Finset α} {c : Char α} (hc : isChar X c)
    {b : Char α} (hb : b ∈ factors X c) : isChar X b ∧ b.card = 2 := by
  obtain ⟨I, hI, rfl⟩ := mem_image.mp hb
  obtain ⟨subset, nonempty, proper⟩ := by simpa only [mem_filter, mem_powerset] using hI
  have leftIn : I.biUnion id ⊆ X := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
    exact state_subset hc (subset hA) hxA
  have nonempty_union (J : Char α) (hJ : J ⊆ c) (nonempty : J.Nonempty) :
      (J.biUnion id).Nonempty := by
    obtain ⟨A, hA⟩ := nonempty
    obtain ⟨x, hx⟩ := hc.2.1 A (hJ hA)
    exact ⟨x, mem_biUnion.mpr ⟨A, hA, hx⟩⟩
  have leftNonempty := nonempty_union I subset nonempty
  have rightNonempty : (X \ I.biUnion id).Nonempty := by
    rw [← state_union_complement hc subset]
    exact nonempty_union _ sdiff_subset
      (sdiff_nonempty.mpr (fun reverse ↦ proper (Subset.antisymm subset reverse)))
  let U := I.biUnion id
  let V := X \ U
  have disj : Disjoint U V := by
    exact Finset.disjoint_left.mpr (fun x hU hV ↦ (mem_sdiff.mp hV).2 hU)
  have ne : U ≠ V := by
    intro eq
    obtain ⟨x, hx⟩ := leftNonempty
    exact (Finset.disjoint_left.mp disj) hx (eq ▸ hx)
  have cover : U ∪ V = X := by
    ext x
    simp only [V, mem_union, mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun hx ↦ leftIn hx) And.left,
      fun hx ↦ or_iff_not_imp_left.mpr (fun h ↦ ⟨hx, h⟩)⟩
  change isChar X {U,V} ∧ ({U,V} : Char α).card = 2
  refine ⟨⟨by simpa using cover, ?_, ?_⟩, Finset.card_pair ne⟩
  · intro A hA
    rcases mem_insert.mp hA with rfl | hA
    · exact leftNonempty
    · rw [mem_singleton.mp hA]
      exact rightNonempty
  · intro A hA B hB different
    rcases mem_insert.mp hA with rfl | hA
    · rcases mem_insert.mp hB with rfl | hB
      · exact (different rfl).elim
      · simpa only [mem_singleton.mp hB] using disj
    · rw [mem_singleton.mp hA] at different ⊢
      rcases mem_insert.mp hB with rfl | hB
      · exact disj.symm
      · exact (different (mem_singleton.mp hB).symm).elim

end CharacterObstructions
