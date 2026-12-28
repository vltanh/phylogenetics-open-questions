import RootPolytomy.Defs

open RootPolytomy

namespace RootPolytomyChallenge

theorem graft_score_offset {X : Type} [Fintype X]
    (T : RootedTree (Option X)) (G : List (RootedTree (Option X)))
    (uniqT : UniqueLabels T) (uniqG : ∀ g ∈ G, UniqueLabels g)
    (noSentinel : none ∉ leaves T)
    (included : ∀ g ∈ G, leaves g ⊆ leaves T) :
    score (graft T) (G.map graft) = score T G + offset G := by
  sorry

theorem administrative_star_score {X : Type} [Fintype X]
    (T : RootedTree (Option X)) (G : List (RootedTree (Option X)))
    (uniqT : UniqueLabels T) (uniqG : ∀ g ∈ G, UniqueLabels g)
    (complete : leaves T = oldTaxa)
    (included : ∀ g ∈ G, leaves g ⊆ oldTaxa) :
    score (graft T) (paddedGenes G) =
      score T G + offset G + (Fintype.card X).choose 2 := by
  sorry

theorem old_local_transitions {X : Type} [Fintype X]
    (hX : 3 ≤ Fintype.card X) (G : List (RootedTree (Option X)))
    (q : Split (Option X)) (old : none ∉ q.parent) :
    Emitted (paddedGenes G) q ↔ Emitted G q := by
  sorry

theorem full_root_transition {X : Type} [Fintype X]
    (hX : 3 ≤ Fintype.card X) (G : List (RootedTree (Option X)))
    (oldGenes : ∀ g ∈ G, none ∉ leaves g)
    (q : Split (Option X)) (root : q.parent = Finset.univ) :
    Emitted (paddedGenes G) q ↔
      (q.left = {none} ∧ q.right = oldTaxa) ∨
      (q.right = {none} ∧ q.left = oldTaxa) := by
  sorry

end RootPolytomyChallenge
