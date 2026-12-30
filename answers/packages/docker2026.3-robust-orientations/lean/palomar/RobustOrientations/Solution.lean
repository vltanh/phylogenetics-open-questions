module

public import RobustOrientations

@[expose] public section

namespace RobustOrientationsChallenge
open RobustOrientations
open Finset

theorem ranked_iff_acyclic {V E : Type} [Fintype V] (G : RobustOrientations.Graph V E) (d : E → Bool) :
    Ranked G d ↔ Acyclic G d := by
  exact RobustOrientations.ranked_iff_acyclic G d

theorem single_iff {V E : Type} [DecidableEq E] [Fintype V] (G : RobustOrientations.Graph V E)
    (d : E → Bool) (e : E) (h : Ranked G d) :
    Ranked G (flip d {e}) ↔
      ¬Relation.TransGen (OtherArc G d e) (G.tail d e) (G.head d e) := by
  exact RobustOrientations.single_iff G d e h

theorem robust_one_iff {V E : Type} [DecidableEq E] [Fintype V] (G : RobustOrientations.Graph V E)
    (d : E → Bool) :
    Robust G d 1 ↔ Ranked G d ∧ Nontransitive G d := by
  exact RobustOrientations.robust_one_iff G d

theorem exists_nontransitive {V E : Type} [DecidableEq E] [Fintype V] (G : RobustOrientations.Graph V E)
    (s t : V) :
    (∃ d : E → Bool, ST G d s t ∧ Robust G d 1) ↔
      (∃ d : E → Bool, ST G d s t ∧ Nontransitive G d) := by
  exact RobustOrientations.exists_nontransitive G s t

theorem left_eq_old {V E : Type} (G : RobustOrientations.Graph V E) (n : ℕ) (p : SubEdge E n) (v : V) :
    (subdivide G n).left p = Sum.inl v ↔ p.2.val = 0 ∧ G.left p.1 = v := by
  exact RobustOrientations.left_eq_old G n p v

theorem right_eq_old {V E : Type} (G : RobustOrientations.Graph V E) (n : ℕ) (p : SubEdge E n) (v : V) :
    (subdivide G n).right p = Sum.inl v ↔ p.2.val = n ∧ G.right p.1 = v := by
  exact RobustOrientations.right_eq_old G n p v

theorem left_eq_inner {V E : Type} (G : RobustOrientations.Graph V E) (n : ℕ) (p : SubEdge E n) (e : E)
    (j : Fin n) :
    (subdivide G n).left p = Sum.inr (e, j) ↔ p.1 = e ∧ p.2.val = j.val + 1 := by
  exact RobustOrientations.left_eq_inner G n p e j

theorem right_eq_inner {V E : Type} (G : RobustOrientations.Graph V E) (n : ℕ) (p : SubEdge E n) (e : E)
    (j : Fin n) :
    (subdivide G n).right p = Sum.inr (e, j) ↔ p.1 = e ∧ p.2.val = j.val := by
  exact RobustOrientations.right_eq_inner G n p e j

theorem subdivide_simple {V E : Type} (G : RobustOrientations.Graph V E) (n : ℕ)
    (hG : G.Simple) : (subdivide G n).Simple := by
  exact RobustOrientations.subdivide_simple G n hG

theorem vertex_count {V E : Type} [Fintype V] [Fintype E] (n : ℕ) :
    Fintype.card (SubVertex V E n) = Fintype.card V + Fintype.card E * n := by
  exact RobustOrientations.vertex_count (V := V) (E := E) n

theorem edge_count {E : Type} [Fintype E] (n : ℕ) :
    Fintype.card (SubEdge E n) = Fintype.card E * (n + 1) := by
  exact RobustOrientations.edge_count (E := E) n

theorem degree_old {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : RobustOrientations.Graph V E) (n : ℕ) (h : G.Simple) (v : V) :
    (subdivide G n).degree (Sum.inl v) = G.degree v := by
  exact RobustOrientations.degree_old G n h v

theorem degree_new {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : RobustOrientations.Graph V E) (n : ℕ) (e : E) (j : Fin n) :
    (subdivide G n).degree (Sum.inr (e,j)) = 2 := by
  exact RobustOrientations.degree_new G n e j

theorem even_bipartite {V E : Type} (G : RobustOrientations.Graph V E) (n : ℕ)
    (h : (n+1) % 2 = 0) : (subdivide G n).Bipartite := by
  exact RobustOrientations.even_bipartite G n h

theorem degree_bound {V E : Type} [Fintype E] [DecidableEq V] [Fintype V]
    (G : RobustOrientations.Graph V E) (h : G.Simple) (v : V) : G.degree v < Fintype.card V := by
  exact RobustOrientations.degree_bound G h v

theorem handshaking {V E : Type} [Fintype E] [DecidableEq V] [Fintype V]
    (G : RobustOrientations.Graph V E) (h : G.Simple) :
    ∑ v, G.degree v = 2 * Fintype.card E := by
  exact RobustOrientations.handshaking G h

theorem cubic_surplus {V E : Type} [Fintype E] [DecidableEq V] [Fintype V]
    (G : RobustOrientations.Graph V E) (h : G.Simple) (cubic : ∀ v, G.degree v = 3) (s : V) :
    Fintype.card V + 1 < Fintype.card E := by
  exact RobustOrientations.cubic_surplus G h cubic s

theorem interpolate (k : ℕ) (hk : 0 < k) (b : ℕ → Bool) (a z : ℚ)
    (hf : (∀ i, i < k → b i = false) → a < z)
    (hb : (∀ i, i < k → b i = true) → z < a) :
    ∃ p : ℕ → ℚ, p 0 = a ∧ p k = z ∧ ∀ i, i < k → Step (b i) (p i) (p (i + 1)) := by
  exact RobustOrientations.interpolate k hk b a z hf hb

theorem endpoint_lt (k : ℕ) (hk : 0 < k) (p : ℕ → ℚ)
    (h : ∀ i, i < k → p i < p (i + 1)) : p 0 < p k := by
  exact RobustOrientations.endpoint_lt k hk p h

theorem ranked_subdivide_iff {V E : Type} (G : RobustOrientations.Graph V E) (n : ℕ)
    (b : SubEdge E n → Bool) :
    Ranked (subdivide G n) b ↔ ∃ r : V → ℚ, Constraints G n b r := by
  exact RobustOrientations.ranked_subdivide_iff G n b

theorem ranked_lift_iff {V E : Type} (G : RobustOrientations.Graph V E) (n : ℕ)
    (d : E → Bool) : Ranked (subdivide G n) (lift d n) ↔ Ranked G d := by
  exact RobustOrientations.ranked_lift_iff G n d

theorem bipolar_lift_iff {V E : Type} (G : RobustOrientations.Graph V E) (n : ℕ) (d : E → Bool)
    (s t : V) :
    Bipolar (subdivide G n) (lift d n) (Sum.inl s) (Sum.inl t) ↔ Bipolar G d s t := by
  exact RobustOrientations.bipolar_lift_iff G n d s t

theorem bipolar_coherent {V E : Type} (G : RobustOrientations.Graph V E) (n : ℕ) {b : SubEdge E n → Bool}
    {s t : V}
    (h : Bipolar (subdivide G n) b (Sum.inl s) (Sum.inl t)) :
    ∃ d : E → Bool, b = lift d n := by
  exact RobustOrientations.bipolar_coherent G n h

theorem st_lift_iff {V E : Type} (G : RobustOrientations.Graph V E) (n : ℕ) (d : E → Bool) (s t : V) :
    ST (subdivide G n) (lift d n) (Sum.inl s) (Sum.inl t) ↔ ST G d s t := by
  exact RobustOrientations.st_lift_iff G n d s t

theorem fullPaths_card {E : Type} [Fintype E] [DecidableEq E] (n : ℕ) (F : Finset (SubEdge E n)) :
    (fullPaths n F).card * (n + 1) ≤ F.card := by
  exact RobustOrientations.fullPaths_card n F

theorem ranked_partial_flip {V E : Type} [Fintype E] [DecidableEq E] (G : RobustOrientations.Graph V E)
    (n : ℕ) (d : E → Bool) (F : Finset (SubEdge E n))
    (h : Ranked G (flip d (fullPaths n F))) :
    Ranked (subdivide G n) (flip (lift d n) F) := by
  exact RobustOrientations.ranked_partial_flip G n d F h

theorem flip_lift_full {E : Type} [DecidableEq E] (n : ℕ) (d : E → Bool) (F : Finset E) :
    flip (lift d n) (F ×ˢ (Finset.univ : Finset (Fin (n + 1)))) = lift (flip d F) n := by
  exact RobustOrientations.flip_lift_full n d F

theorem robust_lift_iff {V E : Type} [Fintype E] [DecidableEq E] (G : RobustOrientations.Graph V E)
    (n : ℕ) (d : E → Bool) (k K : ℕ) (hlo : (n + 1) * k ≤ K) (hhi : K < (n + 1) * (k + 1)) :
    Robust (subdivide G n) (lift d n) K ↔ Robust G d k := by
  exact RobustOrientations.robust_lift_iff G n d k K hlo hhi

theorem exactly_lift_iff {V E : Type} [Fintype E] [DecidableEq E] (G : RobustOrientations.Graph V E)
    (n : ℕ) (d : E → Bool) (hR : Ranked G d) :
    ExactlyRobust (subdivide G n) (lift d n) (n + 1) ↔ Robust G d 1 := by
  exact RobustOrientations.exactly_lift_iff G n d hR

theorem exists_robust_subdivision_iff {V E : Type} [Fintype E] [DecidableEq E]
    (G : RobustOrientations.Graph V E) (n : ℕ) (s t : V) (k K : ℕ)
    (hlo : (n + 1) * k ≤ K) (hhi : K < (n + 1) * (k + 1)) :
    (∃ b : SubEdge E n → Bool,
      ST (subdivide G n) b (Sum.inl s) (Sum.inl t) ∧ Robust (subdivide G n) b K) ↔
    (∃ d : E → Bool, ST G d s t ∧ Robust G d k) := by
  exact RobustOrientations.exists_robust_subdivision_iff G n s t k K hlo hhi

theorem exists_exactly_subdivision_iff {V E : Type} [Fintype E] [DecidableEq E]
    (G : RobustOrientations.Graph V E) (n : ℕ) (s t : V) :
    (∃ b : SubEdge E n → Bool,
      ST (subdivide G n) b (Sum.inl s) (Sum.inl t) ∧
      ExactlyRobust (subdivide G n) b (n + 1)) ↔
    (∃ d : E → Bool, ST G d s t ∧ Robust G d 1) := by
  exact RobustOrientations.exists_exactly_subdivision_iff G n s t

theorem exact_multiple {V E : Type} [Fintype E] [DecidableEq E] (G : RobustOrientations.Graph V E) (n : ℕ)
    (d : E → Bool) (k : ℕ) :
    ExactlyRobust (subdivide G n) (lift d n) ((n + 1)*k) ↔ ExactlyRobust G d k := by
  exact RobustOrientations.exact_multiple G n d k

theorem exact_remainder {V E : Type} [Fintype E] [DecidableEq E] (G : RobustOrientations.Graph V E)
    (n : ℕ) (d : E → Bool) (k r : ℕ) (hpos : 0 < r) (hr : r < n+1) :
    ExactlyRobust (subdivide G n) (lift d n) ((n + 1)*k + r) ↔ Spare G d k := by
  exact RobustOrientations.exact_remainder G n d k r hpos hr

theorem merge_ranks {V E : Type} (G : RobustOrientations.Graph V E) (d : E → Bool) (a b : E) (hab : a ≠ b)
    (ht : G.tail d a = G.tail d b)
    (ha : OmitRank G d a) (hb : OmitRank G d b) : Ranked G d := by
  exact RobustOrientations.merge_ranks G d a b hab ht ha hb

theorem spare_iff_exact {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : RobustOrientations.Graph V E) (d : E → Bool) (k : ℕ)
    (many : Fintype.card V + k < Fintype.card E) :
    Spare G d k ↔ ExactlyRobust G d k := by
  exact RobustOrientations.spare_iff_exact G d k many

theorem exact_iff_robust {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : RobustOrientations.Graph V E) (d : E → Bool) (k : ℕ)
    (many : Fintype.card V + k ≤ Fintype.card E) :
    ExactlyRobust G d k ↔ Robust G d k := by
  exact RobustOrientations.exact_iff_robust G d k many

theorem exact_dense {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : RobustOrientations.Graph V E) (d : E → Bool) (n k r : ℕ) (hr : r < n+1)
    (many : Fintype.card V + k < Fintype.card E) :
    ExactlyRobust (subdivide G n) (lift d n) ((n+1)*k+r) ↔ Robust G d k := by
  exact RobustOrientations.exact_dense G d n k r hr many

theorem exists_exact_dense {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : RobustOrientations.Graph V E) (s t : V) (n k r : ℕ) (hr : r < n+1)
    (many : Fintype.card V + k < Fintype.card E) :
    (∃ b : SubEdge E n → Bool, ST (subdivide G n) b (Sum.inl s) (Sum.inl t) ∧
       ExactlyRobust (subdivide G n) b ((n+1)*k+r)) ↔
    (∃ a : E → Bool, ST G a s t ∧ Robust G a k) := by
  exact RobustOrientations.exists_exact_dense G s t n k r hr many

theorem traversal_mono {V E : Type} {G : RobustOrientations.Graph V E} {d : E → Bool} {x y : V}
    {P Q : Bool → E → Prop} {c : Counts} (h : Traversal G d P x y c) (allow : ∀ t u, P t u → Q t u) :
    Traversal G d Q x y c := by
  exact RobustOrientations.traversal_mono h allow

theorem trim_traversal {V E : Type} {G : RobustOrientations.Graph V E} {d : E → Bool} {x y : V}
    {P : Bool → E → Prop} {c : Counts} (h : Traversal G d P x y c) :
    ∃ U : Bool → Finset E,
      (∀ b e, e ∈ U b → P b e ∧ e ∉ U (!b)) ∧ (∀ b, (U b).card ≤ c b) ∧
      ∃ j, Traversal G d (fun b u => u ∈ U b) x y j ∧ ∀ b, j b ≤ (U b).card := by
  exact RobustOrientations.trim_traversal h

theorem obstruction_iff {V E : Type} [DecidableEq E] [Fintype E] [Fintype V]
    (G : RobustOrientations.Graph V E) (d : E → Bool) (r f : ℕ) (cap : Fintype.card E ≤ r+f) :
    Obstruction G d r f ↔
    ∃ B : Finset E, B.card ≤ r ∧ Bᶜ.card ≤ f ∧ ¬ Ranked G (flip d B) := by
  exact RobustOrientations.obstruction_iff G d r f cap

theorem test_exact {V E : Type} [DecidableEq E] [Fintype E] [Fintype V] (G : RobustOrientations.Graph V E)
    (d : E → Bool) (q : ℕ) (h : q ≤ Fintype.card E) :
    ExactlyRobust G d q ↔ ¬ Obstruction G d q (Fintype.card E - q) := by
  exact RobustOrientations.test_exact G d q h

theorem test_robust {V E : Type} [DecidableEq E] [Fintype E] [Fintype V]
    (G : RobustOrientations.Graph V E) (d : E → Bool) (q : ℕ) :
    Robust G d q ↔ ¬ Obstruction G d q (Fintype.card E) := by
  exact RobustOrientations.test_robust G d q

theorem cubic_bijection {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : RobustOrientations.Graph V E) (s t : V) (n r : ℕ) (h : G.Simple)
    (cubic : ∀ v, G.degree v = 3) (hr : r < n+1) :
    Set.BijOn (fun a : E → Bool => lift a n)
      {a | ST G a s t ∧ Nontransitive G a}
      {b | ST (subdivide G n) b (Sum.inl s) (Sum.inl t) ∧
        ExactlyRobust (subdivide G n) b (n+1+r)} := by
  exact RobustOrientations.cubic_bijection G s t n r h cubic hr

theorem cubic_reduction {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : RobustOrientations.Graph V E) (s t : V) (n r : ℕ) (h : G.Simple)
    (cubic : ∀ v, G.degree v = 3) (hr : r < n+1) :
    (∃ b : SubEdge E n → Bool, ST (subdivide G n) b (Sum.inl s) (Sum.inl t) ∧
        ExactlyRobust (subdivide G n) b (n+1+r)) ↔
    ∃ a : E → Bool, ST G a s t ∧ Nontransitive G a := by
  exact RobustOrientations.cubic_reduction G s t n r h cubic hr

theorem even_reduction {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : RobustOrientations.Graph V E) (s t : V) (q n : ℕ) (hq : 2 ≤ q) (hn : n+1 = 2*(q/2))
    (h : G.Simple) (cubic : ∀ v, G.degree v = 3) :
    (subdivide G n).Simple ∧ (subdivide G n).Bipartite ∧
    (∀ v, (subdivide G n).degree v ≤ 3) ∧
    ((∃ b : SubEdge E n → Bool, ST (subdivide G n) b (Sum.inl s) (Sum.inl t) ∧
        ExactlyRobust (subdivide G n) b q) ↔
      ∃ a : E → Bool, ST G a s t ∧ Nontransitive G a) := by
  exact RobustOrientations.even_reduction G s t q n hq hn h cubic

end RobustOrientationsChallenge
