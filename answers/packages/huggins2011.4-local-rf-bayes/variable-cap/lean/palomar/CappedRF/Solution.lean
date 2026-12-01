module
public import CappedRF.Results
public section

namespace CappedRFChallenge
open CappedRF
open scoped BigOperators

theorem cornerBinary {d : ℕ} (hd : 0 < d) (x : Assignment d) :
    Binary (cube x) :=
  CappedRF.cornerBinary hd x

theorem cornerDistance {d : ℕ} (hd : 0 < d) (a x : Assignment d) :
    rf (cube x) (cube a) = (d : ℤ) - dot a x :=
  CappedRF.cornerDistance hd a x

theorem roundDecision {m d : ℕ} (hd : 0 < d) (A : Fin m → Assignment d)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (C : ℝ) (hC : 0 < C)
    (T : Family d) (hT : Hierarchy T) :
    ∃ x : Assignment d, weightedLoss (fun i => cube (A i)) w C (cube x) ≤
      weightedLoss (fun i => cube (A i)) w C T :=
  CappedRF.roundDecision hd A w hw C hC T hT

theorem pairedScore {m d : ℕ} (hd : 0 < d) (A : Fin m → Assignment d)
    (x : Assignment d) :
    pairLoss A (cube x) = 2 * (m : ℤ) * d - ∑ i, |dot (A i) x| :=
  CappedRF.pairedScore hd A x

theorem decisionEquivalence {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (A : Fin m → Assignment d) (h : ℤ) (binaryOnly : Bool) :
    (∃ T : Family d, (if binaryOnly then Binary T else Hierarchy T) ∧
      pairLoss A T ≤ 2 * (m : ℤ) * d - h) ↔
    ∃ (u : Assignment m) (x : Assignment d), h ≤ bilinear A u x :=
  CappedRF.decisionEquivalence hm hd A h binaryOnly

theorem maximalOptimum {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (hα : 3 ≤ Fintype.card α) (trees : Fin r → Finset (Finset α))
    (htrees : ∀ i, Hierarchy (trees i)) (w : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i)
    (C : ℝ) (hC : 0 < C) :
    ∃ T : Finset (Finset α), Binary T ∧
      MaximalObserved (observed trees) (T ∩ observed trees) ∧
      ∀ V, Binary V → weightedLoss trees w C T ≤ weightedLoss trees w C V :=
  CappedRF.maximalOptimum hα trees htrees w hw C hC

end CappedRFChallenge
