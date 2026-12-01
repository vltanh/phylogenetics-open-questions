module
public import QuartetComponents.Defs

public section
open scoped Classical BigOperators
namespace QuartetComponents

/-- Theorem 1, quantitative projection onto an input-unanimous split. -/
theorem projection (n : ℕ) (hn : 4 ≤ n) (P : Profile n) (hp : 0 < P.card)
    (t : Topology n) (S : Finset (Fin n)) (hs : shared P S) :
    ∃ u : Topology n, hasSplit u S ∧ score P t + P.card * missed t S ≤ score P u := by
  sorry

/-- Theorem 1, every optimizer preserves every shared split. -/
theorem allSplits (n : ℕ) (hn : 4 ≤ n) (P : Profile n) (hp : 0 < P.card)
    (t : Topology n) (ht : optimal P t) : eligible P t := by
  sorry

/-- Theorem 2, decomposition of the unrestricted agreement score on each refinement. -/
theorem scoreParts (n : ℕ) (hn : 4 ≤ n) (P : Profile n) (hp : 0 < P.card)
    (o : Fin n) (t : Topology n) (ht : eligible P t) :
    score P t = P.card * fixedCount P o + ∑ S ∈ vertices P o, localScore P o S t := by
  sorry

/-- Theorem 2, independent selection of locally optimal refinements. -/
theorem globalIffLocal (n : ℕ) (hn : 4 ≤ n) (P : Profile n) (hp : 0 < P.card)
    (o : Fin n) (t : Topology n) :
    optimal P t ↔ eligible P t ∧ ∀ S ∈ vertices P o, bestHere P o S t := by
  sorry

/-- Theorem 2, exact number of optimal labelled trees including ties. -/
theorem countProduct (n : ℕ) (hn : 4 ≤ n) (P : Profile n) (hp : 0 < P.card) (o : Fin n) :
    ({t : Topology n | optimal P t} : Set (Topology n)).ncard =
      ∏ S ∈ vertices P o, (bestCodes P o S).ncard := by
  sorry

/-- Section 3, twice the weighted quartet score is the tripartition sum. -/
theorem doubleScore (d : ℕ) (hd : 4 ≤ d) (w : Weights d) (t : Shape d)
    (ht : t.complete) (r : Topology d) (hr : ∀ Q j, displays t Q j ↔ r.val Q = j) :
    accumulate w t = 2 * ∑ Q : Quad d, w Q (r.val Q) := by
  sorry

/-- Section 3, the subset dynamic program on one strict-consensus vertex. -/
theorem recurrence (d : ℕ) (w : Weights d) (U : Finset (Fin d)) (hu : 2 ≤ U.card) :
    state w U = sSup {z : ℕ | ∃ A B : Finset (Fin d), A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ A ∪ B = U ∧ z = state w A + state w B + tripWeight w A B} := by
  sorry

end QuartetComponents
