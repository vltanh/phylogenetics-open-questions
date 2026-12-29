module

public import AnchoredCycle.Escape

@[expose] public section

namespace AnchoredCycle.Sparse

open Finset
variable {α : Type*} [DecidableEq α] {d : ℕ} {s : Color → α → α} {F : Finset α}

theorem block_size (hs : Safe (2 * d) s) (hd : 1 ≤ d) (a : α) :
    (block s a).card = 3 := by
  rw [block, card_image_of_injective _ (distinct_colors hs hd a)]
  simp [Color]

@[simp] theorem private_iff {x : α} :
    x ∈ privateTaxa s F ↔ ∃ a ∈ F, x ∈ block s a ∧ x ∉ taxa s (F.erase a) := by
  refine ⟨fun h => (mem_filter.mp h).2, ?_⟩
  rintro h
  obtain ⟨a,ha,hx,hn⟩ := h
  exact mem_filter.mpr ⟨mem_taxa.mpr ⟨a,ha,hx⟩, ⟨a,ha,hx,hn⟩⟩

theorem add_one (hs : Safe (2 * d) s) (hd : 1 ≤ d) {a : α}
    (ha : a ∈ F) (he : Escape s F a) :
    (privateTaxa s (F.erase a)).card + 1 ≤ (privateTaxa s F).card := by
  obtain ⟨i,hi⟩ := he
  let R := F.erase a
  let z := s i a
  let P := (block s a).erase z
  let L := (privateTaxa s R).erase z
  have hp : ∀ x ∈ P, x ∉ taxa s R := by
    intro x hx
    obtain ⟨hn,hb⟩ := mem_erase.mp hx
    obtain ⟨j,rfl⟩ := mem_block.mp hb
    exact hi j (fun h => hn (by rw [h]))
  have hl : ∀ x ∈ L, x ∉ block s a := by
    intro x hx hb
    obtain ⟨hn,hx⟩ := mem_erase.mp hx
    have hP : x ∈ P := mem_erase.mpr ⟨hn,hb⟩
    exact hp x hP (mem_filter.mp hx).1
  have hdj : Disjoint L P := by
    rw [disjoint_left]
    intro x hx hx'
    exact hl x hx (mem_erase.mp hx').2
  have hsub : L ∪ P ⊆ privateTaxa s F := by
    intro x hx
    apply private_iff.mpr
    rcases mem_union.mp hx with h | h
    · obtain ⟨b,hb,hx,hn⟩ := private_iff.mp (mem_erase.mp h).2
      refine ⟨b, (mem_erase.mp hb).2, hx, ?_⟩
      intro h'
      obtain ⟨c,hc,hx'⟩ := mem_taxa.mp h'
      obtain ⟨hcb,hc⟩ := mem_erase.mp hc
      by_cases hca : c = a
      · exact hl _ h (hca ▸ hx')
      · exact hn (mem_taxa.mpr ⟨c,mem_erase.mpr ⟨hcb,mem_erase.mpr ⟨hca,hc⟩⟩,hx'⟩)
    · exact ⟨a,ha,(mem_erase.mp h).2,hp _ h⟩
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdj] at hcard
  have hz : z ∈ block s a := mem_block.mpr ⟨i,rfl⟩
  have hP : P.card = 2 := by rw [show P = _ from rfl, card_erase_of_mem hz, block_size hs hd]
  have hL : (privateTaxa s R).card ≤ L.card + 1 := by
    by_cases hm : z ∈ privateTaxa s R
    · rw [show L = _ from rfl, card_erase_add_one hm]
    · simp [L, hm]
  change (privateTaxa s R).card + 1 ≤ _
  omega

/-- `lem:private` Private labels outnumber rows by at least two. -/
theorem private_lower (hs : Safe (2 * d) s) (hn : F.Nonempty) (hc : F.card ≤ d) :
    F.card + 2 ≤ (privateTaxa s F).card := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have hpos := card_pos.mpr hn
    obtain ⟨a,ha,he⟩ := escape_exists hs hn hc
    have hp := add_one hs (by omega) ha he
    have hh := card_erase_add_one ha
    by_cases h : (F.erase a).Nonempty
    · have hi := ih _ (erase_ssubset ha) h (by omega)
      omega
    · have he := not_nonempty_iff_eq_empty.mp h
      have h' : block s a ⊆ privateTaxa s F := by
        intro x hx
        exact private_iff.mpr ⟨a,ha,hx,by simp [he]⟩
      have hc' := card_le_card h'
      rw [block_size hs (by omega)] at hc'
      rw [he, card_empty] at hh
      omega

/-- `lem:private` Distinct triples meet in at most one label. -/
theorem hit_once (hs : Safe (2 * d) s) (hd : 2 ≤ d) {a b : α} (hne : a ≠ b) :
    ((block s a) ∩ (block s b)).card ≤ 1 := by
  have h := escape_exists (F := {a,b}) hs (by simp) (by simpa [hne])
  have aux (u v : α) (ne : u ≠ v) (e : Escape s {u,v} u) :
      (block s u ∩ block s v).card ≤ 1 := by
    obtain ⟨i,h⟩ := e
    have sub : block s u ∩ block s v ⊆ {s i u} := by
      intro x hx
      obtain ⟨hu,hv⟩ := mem_inter.mp hx
      obtain ⟨j,rfl⟩ := mem_block.mp hu
      by_cases hn : j = i
      · simp [hn]
      · exact (h j hn (mem_taxa.mpr ⟨v,by simp [Ne.symm ne],hv⟩)).elim
    exact (card_le_card sub).trans (by simp)
  obtain ⟨x,hx,h⟩ := h
  simp at hx
  rcases hx with rfl | rfl
  · exact aux _ _ hne h
  · rw [inter_comm]
    exact aux _ _ hne.symm (by rwa [pair_comm])

end AnchoredCycle.Sparse
