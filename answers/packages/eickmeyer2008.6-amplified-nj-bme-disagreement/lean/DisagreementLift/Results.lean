module

public import DisagreementLift.Model

@[expose] public section

namespace DisagreementLift

-- BEGIN BLOCK TARGET
/-- Lemma 1, exact BME winner and terminal local cluster sets. -/
theorem local_block : uniqueBME anchorData (completeSides (blockBME.image (mask 8))) ∧
    (blockStates.getLast?.map NJState.recorded) = some ((insert 127 blockNJ).image (mask 7)) ∧
    Disjoint blockBME blockNJ := by
-- END BLOCK TARGET
  -- Enumerate rooted binary trees and run the six weighted-average merges.
  sorry

-- BEGIN Q TARGET
/-- Lemma 1, robustness of every prescribed local Q choice for the required total. -/
theorem block_q_choice (N : ℕ) (hN : 28 ≤ N) (i : Fin 6) :
    let p := (schedule[i.val]?).getD (∅, ∅)
    let s := (blockStates[i.val]?).getD (start blockData)
    p.1 ∈ s.active ∧ p.2 ∈ s.active ∧ p.1 ≠ p.2 ∧
    ∀ A ∈ s.active, ∀ B ∈ s.active, A ≠ B →
      (A,B) ≠ p → (B,A) ≠ p → qAt s N p.1 p.2 < qAt s N A B := by
-- END Q TARGET
  -- Check affine differences in N at N=28 and the positive leading coefficients.
  sorry

-- BEGIN CUT TARGET
/-- Lemma 2, the uniform strict penalty for a missing nontrivial split. -/
theorem cut_penalty {α : Type*} [Fintype α] [DecidableEq α] {v : ℕ}
    (T : Tree α v) (ht : T.isBinary) (A : Finset α)
    (hA : 2 ≤ A.card) (hC : 2 ≤ (Finset.univ \ A).card) :
    (A ∈ T.sides → bmeScore (cut A) T = 1) ∧
    (A ∉ T.sides → 3/2 ≤ bmeScore (cut A) T) := by
-- END CUT TARGET
  -- Use the uniform cyclic order, with intertwining paths on a witness quartet.
  sorry

-- BEGIN LIFT TARGET
/-- Theorem 3, lift any simultaneous pair of method outputs and add ten splits per block. -/
theorem block_replacement {r : ℕ} (hr : 28 ≤ r) (D : Dissimilarity (Fin r))
    (hD : symmetricZero D) (hn : ∀ a b, 0 ≤ D a b) (S : Finset (Fin r))
    (B J : SplitSides (Fin r)) (hb : uniqueBME D B) (hj : stableNJ D J) :
    Fintype.card (Lifted S) = r + 6*S.card ∧
    uniqueBME (liftData D S) (graftSides S B blockBME) ∧
    stableNJ (liftData D S) (graftSides S J blockNJ) ∧
    fullRF (graftSides S B blockBME) (graftSides S J blockNJ) = fullRF B J + 10*S.card := by
-- END LIFT TARGET
  -- Force the block faces, compare cross-block Q, and contract under the pendant gauge.
  sorry

-- BEGIN LARGE TARGET
/-- Corollary 4, robust strict-metric examples for every sufficiently large size. -/
theorem growing_disagreement (n : ℕ) (hn : 34 ≤ n) :
    ∃ (D : Dissimilarity (Fin n)) (B J : SplitSides (Fin n)),
      strictMetric D ∧ uniqueBME D B ∧ stableNJ D J ∧ 5*(n-33) ≤ 3*fullRF B J := by
-- END LARGE TARGET
  -- Start with an additive agreeing backbone in the required congruence class.
  sorry

end DisagreementLift
