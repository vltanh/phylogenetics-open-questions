import AnchoredDecoder.Defs

open AnchoredDecoder

namespace AnchoredDecoderChallenge

/-- Root sector identification inside the complement of the root-pair graph. -/
theorem hybrid_iff_universal {Leaf Branch : Type*} (hybrid : Leaf → Prop)
    (branch : Leaf → Branch)
    (other : ∀ x, ¬ hybrid x → ∃ y, ¬ hybrid y ∧ branch x ≠ branch y)
    (x : Leaf) :
    hybrid x ↔ ∀ y, sectorRelation hybrid branch x y := by
  sorry

/-- Equal attachments give four failed tests. Incomparable attachments instead
have a skeleton LCA strictly higher than both attachments. -/
theorem attachment_equal_from_comparisons {Vertex : Type*} [SemilatticeSup Vertex]
    (u v w : Vertex) (equalLCA : u = v → w ≤ u)
    (differentLCA : u ≠ v → w = u ⊔ v) :
    u = v ↔ ¬ u < v ∧ ¬ v < u ∧ ¬ u < w ∧ ¬ v < w := by
  sorry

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
  sorry

end AnchoredDecoderChallenge
