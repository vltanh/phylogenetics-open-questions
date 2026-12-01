module
public import TripletReflection.Defs
public section

namespace TripletReflection

theorem reduced_iff (X : Taxa) (T : Profile) (hn : 2 ≤ X.card) :
    Reflect X T ↔ ∃ N : Network, N.legal X ∧ Reduced N ∧ displayed X N = T := by
  sorry

theorem frontier_recognition (X : Taxa) (T : Profile) (hn : 3 ≤ X.card)
    (hc : complete X T) :
    Reflect X T ↔ ∃ s, Relation.ReflTransGen (transition (bound X T)) (initial X) s ∧
      accepts X T s := by
  sorry

theorem bounded_witness (X : Taxa) (T : Profile) (hn : 3 ≤ X.card)
    (hc : complete X T) (h : Reflect X T) :
    ∃ N : Network, N.legal X ∧ Reduced N ∧ displayed X N = T ∧
      N.vertices.card ≤ X.card + stateBound X T := by
  sorry

theorem anchor_necessary (X : Taxa) (T : Profile) (d : Nat) (hn : 3 ≤ X.card)
    (hc : complete X T) (hd : cold X T d) (h : Reflect X T) :
    ∃ blocks, scaffold X T d blocks := by
  sorry

theorem anchor_iff (X : Taxa) (T : Profile) (d : Nat) (blocks : List Taxa)
    (hn : 3 ≤ X.card) (hc : complete X T) (hs : scaffold X T d blocks) :
    Reflect X T ↔ ∀ B ∈ blocks, Reflect B (restrict T B) := by
  sorry

theorem core_reduction (X : Taxa) (T : Profile) (hn : 3 ≤ X.card) (hc : complete X T) :
    (∃ L G d, Relation.ReflTransGen (simplifyForest T) [X] L ∧ G ∈ L ∧ 3 ≤ G.card ∧
      cold G (restrict T G) d ∧ (¬ ∃ blocks, scaffold G (restrict T G) d blocks) ∧
      ¬ Reflect X T) ∨
    (∃ L, Relation.ReflTransGen (simplifyForest T) [X] L ∧
      (∀ B ∈ L, 3 ≤ B.card ∧ ∀ x ∈ B, ¬ cold B (restrict T B) x) ∧
      (L.map Finset.card).sum ≤ 3*(ambiguous X T).card ∧
      (Reflect X T ↔ ∀ B ∈ L, Reflect B (restrict T B))) := by
  sorry

end TripletReflection
