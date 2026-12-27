import BlobIsomorphism.Defs

namespace BlobIsomorphism

/-- Section 2. The least labels of disjoint nonempty branches are distinct. -/
theorem disjoint_least_ports (left right : Finset ℕ)
    (hl : left.Nonempty) (hr : right.Nonempty) (hd : Disjoint left right) :
    leastPort left hl ≠ leastPort right hr := by
  sorry

/-- Section 2. Independent compatible blob maps multiply after the bridge
    alignment has fixed all ports. -/
theorem glue_count {I : Type*} [Fintype I] {Whole : Type*} [Fintype Whole]
    (Local : I → Type*) [∀ i, Fintype (Local i)]
    (glue : (∀ i, Local i) ≃ Whole) :
    Fintype.card Whole = ∏ i, Fintype.card (Local i) := by
  sorry

/-- Section 3. The degree sum for two- and three-valent vertices gives
    2r−2 branch vertices when the cycle rank is \(r\). -/
theorem core_size (degreeTwo branchVertices edges r : ℕ) (hr : 0 < r)
    (hdegree : 2 * edges = 2 * degreeTwo + 3 * branchVertices)
    (hrank : edges + 1 = degreeTwo + branchVertices + r) :
    branchVertices = 2 * r - 2 := by
  sorry

/-- Section 3. Reversing a path twice restores all directions. -/
theorem reverse_signs_involution (word : List ℤ) :
    reverseSigns (reverseSigns word) = word := by
  sorry

/-- Section 3. At most two anchored cycle traversals are considered. -/
theorem cycle_count_bound {Maps : Type*} [Fintype Maps] (encode : Maps → Fin 2)
    (h : Function.Injective encode) :
    Fintype.card Maps ≤ 2 := by
  sorry

/-- Theorem 1. A fixed input core gives one starting image choice, at most
    six initial neighbor orders and at most two subsequent choices per vertex. -/
theorem core_search_bound {Maps : Type*} [Fintype Maps]
    (vertices : ℕ) (encode : Maps → (Fin vertices × Fin 6 × (Fin (vertices - 1) → Bool)))
    (h : Function.Injective encode) :
    Fintype.card Maps ≤ branchingBound vertices := by
  sorry

end BlobIsomorphism
