module
public import CappedRF.Defs
public section

namespace CappedRF
open scoped BigOperators

/-- Section 2. Every corner is an actual fully resolved tree. -/
theorem cornerBinary {d : ℕ} (hd : 0 < d) (x : Assignment d) :
    Binary (cube x) := by
  sorry

/-- Section 2. Raw RF distance on the cube in the paper's normalization. -/
theorem cornerDistance {d : ℕ} (hd : 0 < d) (a x : Assignment d) :
    rf (cube x) (cube a) = (d : ℤ) - dot a x := by
  sorry

/-- Lemma 1. Arbitrary weighted observations in the cube, arbitrary feasible decision. -/
theorem roundDecision {m d : ℕ} (hd : 0 < d) (A : Fin m → Assignment d)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (C : ℝ) (hC : 0 < C)
    (T : Family d) (hT : Hierarchy T) :
    ∃ x : Assignment d, weightedLoss (fun i => cube (A i)) w C (cube x) ≤
      weightedLoss (fun i => cube (A i)) w C T := by
  sorry

/-- Theorem 2. Capped loss of the paired matrix profile at an arbitrary corner. -/
theorem pairedScore {m d : ℕ} (hd : 0 < d) (A : Fin m → Assignment d)
    (x : Assignment d) :
    pairLoss A (cube x) = 2 * (m : ℤ) * d - ∑ i, |dot (A i) x| := by
  sorry

/-- Corollary 3. Decision equivalence for either output domain. -/
theorem decisionEquivalence {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (A : Fin m → Assignment d) (h : ℤ) (binaryOnly : Bool) :
    (∃ T : Family d, (if binaryOnly then Binary T else Hierarchy T) ∧
      pairLoss A T ≤ 2 * (m : ℤ) * d - h) ↔
    ∃ (u : Assignment m) (x : Assignment d), h ≤ bilinear A u x := by
  sorry

/-- Theorem 5. Some optimal binary action has a maximal observed split set. -/
theorem maximalOptimum {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (hα : 3 ≤ Fintype.card α) (trees : Fin r → Finset (Finset α))
    (htrees : ∀ i, Hierarchy (trees i)) (w : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i)
    (C : ℝ) (hC : 0 < C) :
    ∃ T : Finset (Finset α), Binary T ∧
      MaximalObserved (observed trees) (T ∩ observed trees) ∧
      ∀ V, Binary V → weightedLoss trees w C T ≤ weightedLoss trees w C V := by
  sorry

end CappedRF
