import CuttableEncoding.Defs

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

end CuttableEncodingChallenge
