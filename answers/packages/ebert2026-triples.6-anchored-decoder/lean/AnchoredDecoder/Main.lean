module

public import AnchoredDecoder.Defs

@[expose] public section

namespace AnchoredDecoder

/-- Root sector identification inside the complement of the root-pair graph. -/
theorem hybrid_iff_universal {Leaf Branch : Type*} (hybrid : Leaf → Prop)
    (branch : Leaf → Branch)
    (other : ∀ x, ¬ hybrid x → ∃ y, ¬ hybrid y ∧ branch x ≠ branch y)
    (x : Leaf) :
    hybrid x ↔ ∀ y, sectorRelation hybrid branch x y := by
  constructor
  · exact fun hx y => Or.inl hx
  · intro full
    by_contra hx
    obtain ⟨y, hy, hd⟩ := other x hx
    exact (full y).elim hx (fun rest => rest.elim hy hd)

/-- Equal attachments give four failed tests. Incomparable attachments instead
have a skeleton LCA strictly higher than both attachments. -/
theorem attachment_equal_from_comparisons {Vertex : Type*} [SemilatticeSup Vertex]
    (u v w : Vertex) (equalLCA : u = v → w ≤ u)
    (differentLCA : u ≠ v → w = u ⊔ v) :
    u = v ↔ ¬ u < v ∧ ¬ v < u ∧ ¬ u < w ∧ ¬ v < w := by
  constructor
  · intro he
    refine ⟨he ▸ lt_irrefl u, he ▸ lt_irrefl u,
      not_lt_of_ge (equalLCA he), ?_⟩
    exact not_lt_of_ge (he ▸ equalLCA he)
  · rintro ⟨_, _, hu, hv⟩
    by_contra hn
    have hw := differentLCA hn
    have ue : u = w := by
      by_contra he
      exact hu (lt_of_le_of_ne (hw.symm ▸ le_sup_left) he)
    have ve : v = w := by
      by_contra he
      exact hv (lt_of_le_of_ne (hw.symm ▸ le_sup_right) he)
    exact hn (ue.trans ve.symm)

/-- Preserving the pairwise LCA map and the proper descendant relation on its
image suffices for preservation under the actual reduction operations. -/
theorem anchored_transport {Leaf Vertex Vertex' : Type*}
    (sourceLCA : Leaf → Leaf → Vertex) (targetLCA : Leaf → Leaf → Vertex')
    (sourceBelow : Vertex → Vertex → Prop) (targetBelow : Vertex' → Vertex' → Prop)
    (move : Vertex → Vertex')
    (mapLCA : ∀ x y, x ≠ y → targetLCA x y = move (sourceLCA x y))
    (mapBelow : ∀ a b, sourceBelow a b ↔ targetBelow (move a) (move b))
    (x y z : Leaf) :
    anchored sourceLCA sourceBelow x y z ↔ anchored targetLCA targetBelow x y z := by
  constructor
  · rintro ⟨hxy, hxz, hyz, h⟩
    refine ⟨hxy, hxz, hyz, ?_⟩
    rw [mapLCA x y hxy, mapLCA x z hxz]
    exact (mapBelow _ _).mp h
  · rintro ⟨hxy, hxz, hyz, h⟩
    refine ⟨hxy, hxz, hyz, (mapBelow _ _).mpr ?_⟩
    simpa only [mapLCA x y hxy, mapLCA x z hxz] using h

end AnchoredDecoder
