module
public import QuartetComponents.Results
public section
open scoped Classical BigOperators
namespace QuartetComponentsChallenge
open QuartetComponents

/-- Theorem 1, best proxy projection gains k times the missed two-by-two quartets. -/
theorem projection (n : ℕ) (hn : 4 ≤ n) (P : Profile n) (hp : 0 < P.card)
    (t : Topology n) (S : Finset (Fin n)) (hs : shared P S) :
    ∃ u : Topology n, hasSplit u S ∧ score P t + P.card * missed t S ≤ score P u := by
  exact QuartetComponents.projection n hn P hp t S hs

/-- Theorem 1, every median refines the strict consensus. -/
theorem allSplits (n : ℕ) (hn : 4 ≤ n) (P : Profile n) (hp : 0 < P.card)
    (t : Topology n) (ht : optimal P t) : eligible P t := by
  exact QuartetComponents.allSplits n hn P hp t ht

/-- Theorem 2, score of a refinement. -/
theorem scoreParts (n : ℕ) (hn : 4 ≤ n) (P : Profile n) (hp : 0 < P.card)
    (o : Fin n) (t : Topology n) (ht : eligible P t) :
    score P t = P.card * fixedCount P o + ∑ S ∈ vertices P o, localScore P o S t := by
  exact QuartetComponents.scoreParts n hn P hp o t ht

/-- Theorem 2, independent maximizers. -/
theorem globalIffLocal (n : ℕ) (hn : 4 ≤ n) (P : Profile n) (hp : 0 < P.card)
    (o : Fin n) (t : Topology n) :
    optimal P t ↔ eligible P t ∧ ∀ S ∈ vertices P o, bestHere P o S t := by
  exact QuartetComponents.globalIffLocal n hn P hp o t

/-- Theorem 2, exact count. -/
theorem countProduct (n : ℕ) (hn : 4 ≤ n) (P : Profile n) (hp : 0 < P.card) (o : Fin n) :
    ({t : Topology n | optimal P t} : Set (Topology n)).ncard =
      ∏ S ∈ vertices P o, (bestCodes P o S).ncard := by
  exact QuartetComponents.countProduct n hn P hp o

/-- Section 3, tripartition weight identity. -/
theorem doubleScore (d : ℕ) (hd : 4 ≤ d) (w : Weights d) (t : Shape d)
    (ht : t.complete) (r : Topology d) (hr : ∀ Q j, displays t Q j ↔ r.val Q = j) :
    accumulate w t = 2 * ∑ Q : Quad d, w Q (r.val Q) := by
  exact QuartetComponents.doubleScore d hd w t ht r hr

/-- Section 3, local subset recurrence. -/
theorem recurrence (d : ℕ) (w : Weights d) (U : Finset (Fin d)) (hu : 2 ≤ U.card) :
    state w U = sSup {z : ℕ | ∃ A B : Finset (Fin d), A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ A ∪ B = U ∧ z = state w A + state w B + tripWeight w A B} := by
  exact QuartetComponents.recurrence d w U hu

end QuartetComponentsChallenge
