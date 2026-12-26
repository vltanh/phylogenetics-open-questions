module

public import ParsimonyMatching.Crossings

@[expose] public noncomputable section

open ParsimonyMatching Finset

namespace ParsimonyMatchingProof

variable {X : Type} [Fintype X] [DecidableEq X]
variable {s p t : Finset X} {f m j : Finset (Finset X)}

lemma cherry_inside (hx : 5 ≤ Fintype.card X) (hf : binarySystem f)
    (hs : displays f s) : ∃ p ⊆ s, p.card = 2 ∧ displays f p := by
  classical
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (opposite s).card from
    lt_of_lt_of_le (by decide) (display_nt hf hs).2)
  let F := univ.filter fun t : Finset X => t ⊆ s ∧ displays f t
  obtain ⟨a,ha,hmin⟩ := F.exists_min_image card ⟨s,mem_filter.mpr
    ⟨mem_univ _, Subset.refl _,hs⟩⟩
  obtain ⟨has,hd⟩ := (mem_filter.mp ha).2
  have hra : r ∉ a := fun h => mem_opposite.mp hr (has h)
  obtain ⟨x,hx',y,hy,hne⟩ := Finset.one_lt_card.mp (show 1 < a.card from (display_nt hf hd).1)
  let p : Finset X := {x,y}
  have hp : p ⊆ a := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact hx'
    · exact (mem_singleton.mp h).symm ▸ hy
  have hpc : p.card = 2 := card_pair hne
  refine ⟨p,hp.trans has,hpc,binary_maximal r (by omega) hf
    ⟨hpc.ge,by rw [card_opposite,hpc]; omega⟩ ?_⟩
  intro t ht
  have hrp : r ∉ p := fun h => hra (hp h)
  have hc := (nested_iff r (s := a) (t := t)).mp
    (display_comp hf.1 hd ⟨t,ht,Or.inl rfl⟩)
  rw [show side r a = a by simp [side,hra]] at hc
  rw [nested_iff r,show side r p = p by simp [side,hrp]]
  rcases hc with h|h|h
  · exact Or.inl (hp.trans h)
  · have hd' : displays f (side r t) := by
      rw [has_side r]
      exact mem_image.mpr ⟨t,ht,(side_eq r).mp (side_same r t)⟩
    have hle := hmin _ (mem_filter.mpr ⟨mem_univ _,h.trans has,hd'⟩)
    rw [eq_of_subset_of_card_le h hle]
    exact Or.inl hp
  exact Or.inr (Or.inr (Disjoint.mono_left hp h))

open Classical in
/-- `lem:cherries` Each side of any internal edge contains a cherry. -/
theorem two_cherries {X : Type} [Fintype X] [DecidableEq X]
    (hx : 5 ≤ Fintype.card X) (f edges : Finset (Finset X))
    (hf : binarySystem f) (hall : ∀ p : Finset X, p.card = 2 → p ∈ edges) :
    2 ≤ (edges.filter (displays f)).card := by
  classical
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < f.card by rw [hf.2.2.2]; omega)
  obtain ⟨p,hp,hpc,hpd⟩ := cherry_inside hx hf (s := s) ⟨_,hs,.inl rfl⟩
  obtain ⟨q,hq,hqc,hqd⟩ := cherry_inside hx hf (s := opposite s)
    ⟨_,hs,.inr (opposite_invol)⟩
  apply one_lt_card.mpr
  refine ⟨p,mem_filter.mpr ⟨hall _ hpc,hpd⟩,q,mem_filter.mpr ⟨hall _ hqc,hqd⟩,?_⟩
  obtain ⟨x,hx'⟩ := card_pos.mp (show 0 < p.card by omega)
  rintro rfl
  exact mem_opposite.mp (hq hx') (hp hx')

end ParsimonyMatchingProof
