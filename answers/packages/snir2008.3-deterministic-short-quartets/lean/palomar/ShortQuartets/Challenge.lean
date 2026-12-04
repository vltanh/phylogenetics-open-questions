import ShortQuartets.Defs

open scoped BigOperators

namespace ShortQuartets

/-- Gate decomposition for Lemma 1. -/
theorem midpoint_max {n : ℕ} (T : Guide n) (p : LeafPair n) (x : T.Point) :
    max (T.dist x (T.leaf p.1)) (T.dist x (T.leaf p.2)) =
      pairRadius T p + T.dist x (guideMidpoint T p) := by
  sorry

/-- Lemma 1, the candidate test for a specified pair. -/
theorem midpoint_ball {n : ℕ} (T : Guide n) (Q : Finset (Fin n)) (p : LeafPair n)
    (ha : p.1 ∈ Q) (hb : p.2 ∈ Q) :
    diameter T Q = leafDist T p.1 p.2 ↔ inBall T (guideMidpoint T p) (pairRadius T p) Q := by
  sorry

/-- Section 2, every quartet emits at exactly one pair. -/
theorem unique_emission {n : ℕ} (T : Guide n) (Q : Finset (Fin n))
    (hQ : Q ∈ quartets n) :
    ∃! p : LeafPair n, emits T p Q := by
  sorry

/-- Theorem 1, the threshold operation retains exactly the requested diameters. -/
theorem threshold_exact {n : ℕ} (T : Guide n) (stream : List (Finset (Fin n)))
    (hs : diameterOrdered T stream) (h : ℝ≥0) (Q : Finset (Fin n)) :
    Q ∈ atMost T stream h ↔ Q ∈ quartets n ∧ diameter T Q ≤ h := by
  sorry

/-- Theorem 1, the size-constrained objective with a mandatory set. -/
theorem budget_optimum {n : ℕ} (T : Guide n) (stream : List (Finset (Fin n)))
    (hs : diameterOrdered T stream) (F : Finset (Finset (Fin n))) (B : ℕ)
    (hF : F ⊆ quartets n) (hlo : F.card ≤ B) (hhi : B ≤ (quartets n).card)
    (f : ℝ≥0 → ℝ) (hm : Monotone f) :
    let S := withBudget stream F B
    F ⊆ S ∧ S ⊆ quartets n ∧ S.card = B ∧
      ∀ U : Finset (Finset (Fin n)), F ⊆ U → U ⊆ quartets n → U.card = B →
        (∑ Q ∈ S, f (diameter T Q)) ≤ ∑ Q ∈ U, f (diameter T Q) := by
  sorry

/-- Theorem 2, all diameter pairs of a quartet share a midpoint. -/
theorem center_unique {n : ℕ} (T : Guide n) (Q : Finset (Fin n))
    (p q : LeafPair n) (hp : isDiameterPair T Q p) (hq : isDiameterPair T Q q) :
    guideMidpoint T p = guideMidpoint T q := by
  sorry

/-- Theorem 2, finite counting with empty directional slots. -/
theorem count_at_center {n : ℕ} (T : Guide n) (m : T.Point) (r : ℝ≥0) (hr : 0 < r) :
    ((quartetsAtCenter T m r).card : ℤ) =
      spanningCount (insideCount T m r) (boundaryCount T m r) := by
  sorry

end ShortQuartets
