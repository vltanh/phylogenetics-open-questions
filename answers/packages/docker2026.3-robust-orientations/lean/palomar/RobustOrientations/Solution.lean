import RobustOrientations.Main

open RobustOrientations

namespace RobustOrientationsChallenge

theorem robust_lift_iff {V E : Type} [Fintype E] [DecidableEq E]
    (G : Graph V E) (n : ℕ) (d : E → Bool) (k K : ℕ)
    (hlo : (n + 1) * k ≤ K) (hhi : K < (n + 1) * (k + 1)) :
    Robust (subdivide G n) (lift d n) K ↔ Robust G d k :=
  RobustOrientations.robust_lift_iff G n d k K hlo hhi

theorem exactly_lift_iff {V E : Type} [Fintype E] [DecidableEq E]
    (G : Graph V E) (n : ℕ) (d : E → Bool) (hR : Ranked G d) :
    ExactlyRobust (subdivide G n) (lift d n) (n + 1) ↔ Robust G d 1 :=
  RobustOrientations.exactly_lift_iff G n d hR

theorem exists_robust_subdivision_iff {V E : Type} [Fintype E] [DecidableEq E]
    (G : Graph V E) (n : ℕ) (s t : V) (k K : ℕ)
    (hlo : (n + 1) * k ≤ K) (hhi : K < (n + 1) * (k + 1)) :
    (∃ b : SubEdge E n → Bool,
      ST (subdivide G n) b (Sum.inl s) (Sum.inl t) ∧ Robust (subdivide G n) b K) ↔
    (∃ d : E → Bool, ST G d s t ∧ Robust G d k) :=
  RobustOrientations.exists_robust_subdivision_iff G n s t k K hlo hhi

theorem exists_exactly_subdivision_iff {V E : Type} [Fintype E] [DecidableEq E]
    (G : Graph V E) (n : ℕ) (s t : V) :
    (∃ b : SubEdge E n → Bool,
      ST (subdivide G n) b (Sum.inl s) (Sum.inl t) ∧
      ExactlyRobust (subdivide G n) b (n + 1)) ↔
    (∃ d : E → Bool, ST G d s t ∧ Robust G d 1) :=
  RobustOrientations.exists_exactly_subdivision_iff G n s t

theorem ranked_iff_acyclic {V E : Type} [Fintype V]
    (G : Graph V E) (d : E → Bool) : Ranked G d ↔ Acyclic G d :=
  RobustOrientations.ranked_iff_acyclic G d

theorem subdivide_simple {V E : Type} (G : Graph V E) (n : ℕ)
    (hG : G.Simple) : (subdivide G n).Simple :=
  RobustOrientations.subdivide_simple G n hG

theorem vertex_count {V E : Type} [Fintype V] [Fintype E] (n : ℕ) :
    Fintype.card (SubVertex V E n) = Fintype.card V + Fintype.card E * n :=
  RobustOrientations.vertex_count (V := V) (E := E) n

theorem edge_count {E : Type} [Fintype E] (n : ℕ) :
    Fintype.card (SubEdge E n) = Fintype.card E * (n + 1) :=
  RobustOrientations.edge_count (E := E) n

end RobustOrientationsChallenge
