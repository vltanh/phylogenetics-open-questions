module

public import GMIPivot.Model

public section

open scoped BigOperators

namespace GMIPivot

-- BEGIN CROSS TARGET
/-- Theorem 1. A pairwise single-hole resultant is already a cubic combination. -/
theorem cross_edge_certificate {n : ℕ} {K : Type*} [CommRing K]
    (splits : Finset (Side n))
    (hs : SplitFamily splits) {e f : Side n} (he : e ∈ splits)
    (hf : f ∈ splits) (hd : e ≠ f) (p : Pivot e) (q : Pivot f) (s : Bool)
    (hp : p.SingleHole s) (hq : q.SingleHole s) :
    let v := visibleVar n K
    let d := q.delta v * p.numerator v s - p.delta v * q.numerator v s
    d ∈ selectedIdeal K splits ∧
      ∃ a g : Fin 4 → ObservedRing n K,
        (∀ i, (a i).totalDegree ≤ 2 ∧ (g i = 0 ∨ IsObservedGenerator splits (g i) ∨
          IsObservedGenerator splits (-g i))) ∧
        d = ∑ i, a i * g i := by
-- END CROSS TARGET
  sorry -- Orient disjoint row sides and cancel the two identical double sums.

-- BEGIN COMPLETE TARGET
/-- Theorem 2. Simultaneous rank-two completion over any commutative ring. -/
theorem simultaneous_completion {n : ℕ} {K : Type*} [CommRing K]
    (splits : Finset (Side n)) (hs : SplitFamily splits) (hne : splits.Nonempty)
    (pivots : ∀ e : {e : Side n // e ∈ splits}, Pivot e.val)
    (hm : ∀ e, (pivots e).Mixed)
    (q : Visible n → K) (hobs : observedTests splits q)
    (hunit : ∀ e, IsUnit ((pivots e).delta (observedEntries q))) :
    (∃! z : K × K, fullTests splits (completedEntries q z)) ∧
    ∀ z : K × K, fullTests splits (completedEntries q z) →
      ∀ e : {e : Side n // e ∈ splits}, ∀ s : Bool,
        (pivots e).delta (observedEntries q) * (if s then z.2 else z.1) =
          (pivots e).numerator (observedEntries q) s := by
-- END COMPLETE TARGET
  sorry -- Use the observed Schur identities, pairwise compatibility and factorization.

-- BEGIN SATURATION TARGET
/-- Corollary 3. Saturation computes the actual elimination ideal. -/
theorem elimination_by_saturation {n : ℕ} (splits : Finset (Side n))
    (hs : SplitFamily splits) (hne : splits.Nonempty)
    (pivots : ∀ e : {e : Side n // e ∈ splits}, Pivot e.val)
    (hm : ∀ e, (pivots e).Mixed)
    (hprime : (fullIdeal ℂ splits).IsPrime) (f : ObservedRing n ℂ) :
    inclusion n ℂ f ∈ fullIdeal ℂ splits ↔
      ∃ k : ℕ, (productPivot ℂ splits pivots) ^ k * f ∈ selectedIdeal ℂ splits := by
-- END SATURATION TARGET
  sorry -- Apply simultaneous completion in the localized quotient, then contract.

end GMIPivot
