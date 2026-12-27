module

public import CuttableEncoding.ReductionDefs

@[expose] public section

open CuttableEncoding

namespace CuttableEncodingChallenge

theorem eligible_distance_in_forest {V X : Type} [Fintype V] [Fintype X]
    (K : Graph V) (label : X ↪ V) {L d : ℕ} (hL : 2 ≤ L)
    (hCore : CoreBinary K.Adj label) {a b : X}
    (hDistance : Shortest K.Adj (label a) (label b) d)
    (hEligible : Eligible K.Adj label L (label a) (label b) d) :
    Shortest (ForestAdj K.Adj label L) (label a) (label b) d := by
  sorry

theorem covered_core_encodes {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    (K : Graph V) (J : Graph W) (label : X ↪ V) (other : X ↪ W)
    {L : ℕ} (hL : 2 ≤ L) (d : X → X → ℕ)
    (hK : CoreBinary K.Adj label) (hJ : CoreBinary J.Adj other)
    (hMetricK : ∀ a b, Shortest K.Adj (label a) (label b) (d a b))
    (hMetricJ : ∀ a b, Shortest J.Adj (other a) (other b) (d a b))
    (hKForest : ForestPromise K.Adj label L d)
    (hJForest : ForestPromise J.Adj other L d) :
    SameCore K.Adj J.Adj label other := by
  sorry

theorem quartet_and_weighted_distance_collision {q : ℕ} (hq : 1 ≤ q) :
    ∃ (n m : ℕ) (G H : Graph (Fin n)) (labels : Fin m ↪ Fin n)
      (w₁ w₂ : Fin n → Fin n → ℕ) (d : Fin m → Fin m → ℕ),
      m = 4 * max q 2 ∧ Binary G.Adj labels ∧ Binary H.Adj labels ∧
      Cuttable G.Adj q ∧ Cuttable H.Adj q ∧ ¬ SameCore G.Adj H.Adj labels labels ∧
      (∀ t : Fin 4 ↪ Fin m, DisplaysSplit G.Adj labels t ↔ DisplaysSplit H.Adj labels t) ∧
      HasWeightedMetric G.Adj labels w₁ d ∧ HasWeightedMetric H.Adj labels w₂ d := by
  sorry

theorem unit_distance_collision (q : ℕ) :
    ∃ (n m : ℕ) (G H : Graph (Fin n)) (labels : Fin m ↪ Fin n) (d : Fin m → Fin m → ℕ),
      4 ≤ m ∧ Binary G.Adj labels ∧ Binary H.Adj labels ∧
      Cuttable G.Adj q ∧ Cuttable H.Adj q ∧ ¬ SameCore G.Adj H.Adj labels labels ∧
      ∀ a b, Shortest G.Adj (labels a) (labels b) (d a b) ∧
        Shortest H.Adj (labels a) (labels b) (d a b) := by
  sorry

theorem skeleton_encoding {X : Type} (S T : Skeleton X) (s : S.Valid) (t : T.Valid)
    (h : S.Cards T) : S = T := by
  sorry

theorem open_pole_encoding {X : Type} (P Q : Poles X) (h : P.OpenCards Q) :
    ∃ s, ∀ a b, P.Trace Q s a b := by
  sorry

theorem kernel_alignment {V W I : Type} [Fintype V] [Fintype W] [Fintype I]
    (K : Kernel V I) (J : Kernel W I) (ordered : I → Prop)
    (p : K.Regular) (q : J.Regular) (d : K.Reads J ordered) :
    K.Aligned J ordered := by
  sorry

theorem decorated_kernel_encoding {V W I X : Type} [Fintype V] [Fintype W] [Fintype I]
    (K : Kernel V I) (J : Kernel W I) (P Q : Poles X) (tag : X → I)
    (cover : Function.Surjective tag) (p : K.Regular) (q : J.Regular)
    (h : P.ClosedCards Q K J tag) : P.Joined Q K J tag := by
  sorry

theorem open_blob_encoding {X : Type} (P Q : Poles X) (h : P.OpenCards Q) :
    SameCore (Poles.expand Poles.anchor P (Poles.uniqueTag X)).Adj
      (Poles.expand Poles.anchor Q (Poles.uniqueTag X)).Adj P.anchored Q.anchored := by
  sorry

theorem closed_blob_encoding {V W I X : Type} [Fintype V] [Fintype W] [Fintype I]
    (K : Kernel V I) (J : Kernel W I) (P Q : Poles X) (tag : X → I)
    (cover : Function.Surjective tag) (p : K.Regular) (q : J.Regular)
    (h : P.ClosedCards Q K J tag) :
    SameCore (Poles.expand K P tag).Adj (Poles.expand J Q tag).Adj
      (P.labels tag V) (Q.labels tag W) := by
  sorry

theorem forest_transfer {V W I : Type} [Fintype V] [Fintype W] [Fintype I]
    (K : Kernel V I) (J : Kernel W I) (ordered : I → Prop)
    (p : K.Regular) (q : J.Attached) (d : K.Reads J ordered) :
    J.Regular := by
  sorry

theorem normalized_quarnet_encoding {B X N : Type} {D V W : B → Type}
    (S T : Skeleton X) (s : S.Valid) (t : T.Valid) (cards : S.Cards T)
    (F : ∀ i, Graph (V i)) (G : ∀ i, Graph (W i))
    (l : ∀ i, D i ↪ V i) (m : ∀ i, D i ↪ W i)
    (panels : ∀ i, PartCards (F i) (G i) (l i) (m i))
    (wiring : Skeleton X → Graph (Assemble.Bundle D N)) (taxa : X ↪ N) :
    SameCore (Assemble.combine F l (wiring S)).Adj (Assemble.combine G m (wiring T)).Adj
      (Assemble.labels V taxa) (Assemble.labels W taxa) := by
  sorry

theorem smoothed_quarnet_encoding {B X N : Type} {D V W : B → Type}
    (S T : Skeleton X) (s : S.Valid) (t : T.Valid) (cards : S.Cards T)
    (F : ∀ i, Graph (V i)) (G : ∀ i, Graph (W i))
    (l : ∀ i, D i ↪ V i) (m : ∀ i, D i ↪ W i)
    (panels : ∀ i, PartCards (F i) (G i) (l i) (m i))
    (wiring : Skeleton X → Graph (Assemble.Bundle D N)) (taxa : X ↪ N) :
    Smooth.Same (Assemble.combine F l (wiring S)) (Assemble.labels V taxa)
      (Assemble.combine G m (wiring T)) (Assemble.labels W taxa) := by
  sorry

theorem induced_quarnet_encoding {B X N : Type} {D V W : B → Type}
    (S T : Skeleton X) (s : S.Valid) (t : T.Valid) (u : S.Unit) (v : T.Unit)
    (agree : ∀ a b c d, S.Together a b c d ↔ T.Together a b c d)
    (F : ∀ i, Graph (V i)) (G : ∀ i, Graph (W i))
    (l : ∀ i, D i ↪ V i) (m : ∀ i, D i ↪ W i)
    (panels : ∀ i, PartCards (F i) (G i) (l i) (m i))
    (wiring : Skeleton X → Graph (Assemble.Bundle D N)) (taxa : X ↪ N) :
    Smooth.Same (Assemble.combine F l (wiring S)) (Assemble.labels V taxa)
      (Assemble.combine G m (wiring T)) (Assemble.labels W taxa) := by
  sorry

end CuttableEncodingChallenge
