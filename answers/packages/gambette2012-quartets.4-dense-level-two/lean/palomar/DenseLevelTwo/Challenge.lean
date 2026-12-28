module

public import DenseLevelTwo.AnchorDefs

@[expose] public section

namespace DenseLevelTwo

open scoped BigOperators

theorem rank_injective (n : ℕ) : Function.Injective (@rank n) := by
  sorry

theorem pairing_support {A : Type*} [DecidableEq A] (a b c d : A) :
    support (pairing a b c d) = {a, b, c, d} := by
  sorry

theorem ordered_fillers_dense (n : ℕ) : dense (orderedFillers n) := by
  sorry

theorem reduction_is_dense {n : ℕ} (G : SimpleGraph (Fin n)) : dense (reduce G) := by
  sorry

theorem two_cell_reduction_is_dense {n : ℕ} (G : SimpleGraph (Fin n)) : dense (reduceTwo G) := by
  sorry

theorem two_crossing_paths_impossible {V : Type*} (adj : V → V → Prop)
    (side : V → Bool) (w : V)
    (hcut : ∀ a b, adj a b → side a ≠ side b → w = a ∨ w = b)
    {a b c d : V} {p q : List V}
    (hab : side a ≠ side b) (hcd : side c ≠ side d)
    (hp : path adj a b p) (hq : path adj c d q) :
    ∃ x, x ∈ p ∧ x ∈ q := by
  sorry

theorem bridge_crossing_paths_meet {A : Type*} (N : Network A)
    (e : Fin N.edgeCount) {a b c d : Fin N.vertexCount} {p q : List (Fin N.vertexCount)}
    (ha : Relation.ReflTransGen (N.without e) (N.ends e).1 a)
    (hb : ¬ Relation.ReflTransGen (N.without e) (N.ends e).1 b)
    (hc : Relation.ReflTransGen (N.without e) (N.ends e).1 c)
    (hd : ¬ Relation.ReflTransGen (N.without e) (N.ends e).1 d)
    (hp : path N.edgeAdj a b p) (hq : path N.edgeAdj c d q) :
    ∃ x, x ∈ p ∧ x ∈ q := by
  sorry

theorem anchor_layout_enumeration (a b c : List Anchor)
    (hp : (a ++ b ++ c).Perm (List.finRange 6)) : (a, b, c) ∈ allAnchorLayouts := by
  sorry

theorem thin_anchor_table_layouts :
    allAnchorLayouts.all thinGood = true := by
  sorry

theorem thin_anchor_accepted (a b c : List Anchor)
    (hp : (a ++ b ++ c).Perm (List.finRange 6)) :
    acceptsThinAnchorTable (a,b,c) = true ↔ (a,b,c) ∈ expectedAnchorLayouts := by
  sorry

theorem thin_anchor_pairs (a b c : List Anchor)
    (hp : (a ++ b ++ c).Perm (List.finRange 6))
    (hq : acceptsThinAnchorTable (a,b,c) = true) :
    a ∈ allowedPairs ∧ b ∈ allowedPairs ∧ c ∈ allowedPairs := by
  sorry

theorem intended_anchor_layout :
    acceptsThinAnchorTable ([0, 3], [1, 4], [2, 5]) = true := by
  sorry

theorem thin_anchor_cell_multiplicity :
    ∀ s : Finset Anchor, s.card = 4 →
      (thinAnchorFinset.filter fun q => support q = s).card = 2 := by
  sorry

end DenseLevelTwo
