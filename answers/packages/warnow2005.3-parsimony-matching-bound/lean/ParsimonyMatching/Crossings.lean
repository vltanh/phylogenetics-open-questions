module

public import ParsimonyMatching.Coupling

@[expose] public noncomputable section

open ParsimonyMatching Finset

namespace ParsimonyMatchingProof

variable {X : Type} [Fintype X] [DecidableEq X]
variable {s p t : Finset X} {f m j : Finset (Finset X)}

lemma pair_intact (hp : p.card = 2) (ht : nontrivial t) (hc : compatible t p)
    {x y : X} (hx : x ∈ p) (hy : y ∈ p) : x ∈ t ↔ y ∈ t := by
  have hsub {u : Finset X} (hu : 2 ≤ u.card) (hd : Disjoint u (opposite p)) : u = p := by
    refine eq_of_subset_of_card_le ?_ (hp.trans_le hu)
    intro a ha
    by_contra hn
    exact disjoint_left.mp hd ha (mem_opposite.mpr hn)
  rcases hc with h|h|h|h
  · exact iff_of_false (disjoint_left.mp h.symm hx) (disjoint_left.mp h.symm hy)
  · have ht' {z : X} (hz : z ∈ p) := disjoint_left.mp h.symm hz
    simpa using iff_of_true (ht' hx) (ht' hy)
  · rw [hsub ht.1 h]
    exact iff_of_true hx hy
  · have he := hsub ht.2 h
    have hn : x ∈ opposite t := he.symm ▸ hx
    have hn' : y ∈ opposite t := he.symm ▸ hy
    exact iff_of_false (mem_opposite.mp hn) (mem_opposite.mp hn')

lemma forced_pendant (hf : binarySystem f) (hj : changeRealizes f s j)
    (hp : p.card = 2) (hd : displays f p) (hc : ¬ compatible s p) :
    ∃ x ∈ p, ({x} : Finset X) ∈ j := by
  obtain ⟨x,hxs,hxp⟩ := not_disjoint_iff.mp (fun h => hc (.inl h))
  obtain ⟨y,hys,hyp⟩ := not_disjoint_iff.mp (fun h => hc (.inr (.inl h)))
  by_contra! hn
  have he : j.filter (x ∈ ·) = j.filter (y ∈ ·) := by
    apply filter_congr
    intro t ht
    rcases mem_union.mp (hj.1 ht) with h|h
    · exact pair_intact hp (hf.2.1 _ h)
        (display_comp hf.1 ⟨t,h,.inl rfl⟩ hd) hxp hyp
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    have hne (z : X) (hz : z ∈ p) : z ≠ a := fun hh => hn z hz (hh.symm ▸ ht)
    simp [hne x hxp,hne y hyp]
  have hv : x ∈ paritySet j ↔ y ∈ paritySet j := by simp [paritySet,he]
  rcases hj.2 with h|h
  · rw [← h] at hv
    exact mem_opposite.mp hys (hv.mp hxs)
  · rw [← h] at hv
    exact mem_opposite.mp (hv.mpr hys) hxs

lemma parity_size (h : ∀ t ∈ j, (t : Finset X).card = 1) :
    (paritySet j).card ≤ j.card := by
  have hh : paritySet j ⊆ j.biUnion id := by
    intro x hx
    obtain ⟨r,hr⟩ := (mem_filter.mp hx).2
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (j.filter (x ∈ ·)).card by omega)
    exact mem_biUnion.mpr ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
  have hl := (card_le_card hh).trans card_biUnion_le
  rw [sum_congr rfl (show ∀ t ∈ j, (id t).card = 1 from h)] at hl
  simpa using hl

/-- `prop:crossing` Each incompatible cherry consumes a pendant change. Equality needs an entire side. -/
theorem crossing_changes {X : Type} [Fintype X] [DecidableEq X]
    (f m : Finset (Finset X)) (s : Finset X)
    (hf : binarySystem f) (hm : isMatching m)
    (hd : ∀ p ∈ m, displays f p) (hc : ∀ p ∈ m, ¬ compatible s p) :
    m.card ≤ binaryLength f s ∧
    (m.card < min s.card (opposite s).card → m.card < binaryLength f s) := by
  obtain ⟨j,hj,hl⟩ := length_attained f s
  have h (p : ↥m) := forced_pendant hf hj (hm.1 p p.property)
    (hd p p.property) (hc p p.property)
  choose pick hp hmem using h
  let g : ↥m → ↥(j.filter (fun t => t.card = 1)) :=
    fun p => ⟨{pick p},mem_filter.mpr ⟨hmem p,card_singleton _⟩⟩
  have hi : Function.Injective g := by
    intro p q he
    have hval : pick p = pick q := by simpa [g] using congrArg Subtype.val he
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (hm.2 p p.property q q.property hn) (hp p) (hval.symm ▸ hp q)
  have hle : m.card ≤ (j.filter (fun t => t.card = 1)).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hi
  have ht : m.card ≤ j.card := hle.trans (card_filter_le _ _)
  rw [← hl]
  refine ⟨ht,fun ha => lt_of_le_of_ne ht ?_⟩
  intro he
  have hpend := card_filter_eq_iff.mp (le_antisymm (card_filter_le _ _) (he ▸ hle))
  have hsmall := parity_size hpend
  rcases hj.2 with h'|h' <;> rw [← h'] at hsmall <;> omega

end ParsimonyMatchingProof
