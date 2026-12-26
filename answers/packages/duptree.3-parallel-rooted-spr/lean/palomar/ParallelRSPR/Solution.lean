import ParallelRSPR.Defs

set_option autoImplicit false

open scoped BigOperators

namespace ParallelRSPRChallenge

open ParallelRSPR

noncomputable section

/-- Theorem 1, the direct rooted-reconciliation test agrees with the interval cases. -/
theorem duplicationEvent {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (Finset X)) (prune target left right : Finset X)
    (hC : binaryClades C) (hp : prune ∈ C) (hproper : prune ≠ Finset.univ)
    (ht : target ∈ backbone C prune) (hl : left.Nonempty) (hr : right.Nonempty) :
    dup (regraft C prune target) left right ↔ eventDup C prune target left right := by
  sorry

/-- Theorem 1, summing the endpoint updates recovers every cell of a score row. -/
theorem prefixRecoversRow {I : Type*} [Fintype I] (events : I → Event)
    (constant : ℤ) (j : ℕ) (hevents : ∀ i, (events i).start ≤ (events i).stop) :
    constant + (∑ i, active (events i) j) =
      constant + ∑ k ∈ Finset.range (j+1), ∑ i, difference (events i) k := by
  sorry

/-- Theorem 1, the score row is valid with arbitrary integer gene-family scaling. -/
theorem exactWeightedScore {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    (C : Finset (Finset X)) (prune target : Finset X)
    (left right : I → Finset X) (weight : I → ℤ)
    (hC : binaryClades C) (hp : prune ∈ C) (hproper : prune ≠ Finset.univ)
    (ht : target ∈ backbone C prune)
    (hl : ∀ i, (left i).Nonempty) (hr : ∀ i, (right i).Nonempty) :
    (∑ i, weight i * indicator (dup (regraft C prune target) (left i) (right i))) =
      (∑ i, weight i * indicator (eventDup C prune target (left i) (right i))) := by
  sorry

/-- Theorem 2, reducing exact worker optima gives the ordered optimum of the sweep. -/
theorem workerMinima {C I : Type*} [DecidableEq C] [Fintype I]
    (candidates : Finset C) (chunks : I → Finset C) (workerBest : I → C)
    (score : C → ℤ) (rank : C → ℕ) (best : C)
    (hcover : ∀ c, c ∈ candidates ↔ ∃ i, c ∈ chunks i)
    (hworker : ∀ i, leastIn (preferred score rank) (chunks i) (workerBest i))
    (hbest : leastIn (preferred score rank) (Finset.univ.image workerBest) best) :
    leastIn (preferred score rank) candidates best := by
  sorry

/-- Theorem 3, complete tied-move collection survives the worker reduction. -/
theorem tiedReduction {C I : Type*} (candidates : Finset C)
    (chunks : I → Finset C) (workerBest : I → C)
    (score : C → ℤ) (rank : C → ℕ) (best : C)
    (hcover : ∀ c, c ∈ candidates ↔ ∃ i, c ∈ chunks i)
    (hworker : ∀ i, leastIn (preferred score rank) (chunks i) (workerBest i))
    (hbest : leastIn (preferred score rank) candidates best) (c : C) :
    (c ∈ candidates ∧ score c = score best) ↔
      ∃ i, c ∈ chunks i ∧ score c = score (workerBest i) ∧
        score (workerBest i) = score best := by
  sorry

/-- Theorem 3, a completed final plateau has no improving edge. -/
theorem plateauCertificate {T : Type*} (G : SimpleGraph T) (score : T → ℤ)
    (seed : T) (seen : Set T) (hseed : seed ∈ seen)
    (hclosed : ∀ x ∈ seen, ∀ y, G.Adj x y → score y = score seed → y ∈ seen)
    (hexamined : ∀ x ∈ seen, ∀ y, G.Adj x y → score seed ≤ score y) :
    ∀ x ∈ equalComponent G score seed, ∀ y, G.Adj x y → score seed ≤ score y := by
  sorry

end

end ParallelRSPRChallenge
