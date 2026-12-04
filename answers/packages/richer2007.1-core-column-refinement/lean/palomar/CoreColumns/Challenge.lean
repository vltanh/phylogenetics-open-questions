import CoreColumns.Model

open CoreColumns
open scoped BigOperators

namespace CoreColumnsChallenge

theorem score_additivity {n : ℕ} (outside : ℕ) (R : List (RefSample n)) (A : Aln n) :
    expectedScore outside R A = (A.map (collectReward outside R)).sum := by
  sorry

theorem count_indexed_reward {n v e : ℕ} (G : Fin e → RefEdge n v)
    (s t : Fin v) (L outside : ℕ) (F B : Fin v → ℕ → ℚ)
    (fwd : IsForward G s L F) (bwd : IsBackward G t outside L B)
    (order : ∀ i, (G i).source < (G i).target)
    (terminal : ∀ i, (G i).source ≠ t)
    (paths : List (History e)) (complete : ∀ p, p ∈ paths ↔ edgePath G s p t)
    (distinct : paths.Nodup) (uniqueColumn : ∀ p ∈ paths, (allColumns G p).Nodup)
    (lengthCap : ∀ p ∈ paths, edgeMass G p ≠ 0 → (marks G p).length ≤ L)
    (nonnegative : ∀ i, 0 ≤ (G i).unmarked ∧ 0 ≤ (G i).marked)
    (mass : 0 < totalMass (paths.map fun p => (edgeMass G p, marks G p)))
    (c : Col n) :
    countReward G t L F B c =
      collectReward outside (paths.map fun p => (edgeMass G p, marks G p)) c := by
  sorry

theorem masked_paths_iff {n : ℕ} (W A : Aln n) (free : Finset (Fin n))
    (valid : ∀ c ∈ W, validColumn c = true) :
    Walk (maskedEdge W free) (fun _ => 0) A (goal W free) ↔ masked W A free := by
  sorry

theorem baseline_feasible {n : ℕ} (W : Aln n) (free : Finset (Fin n))
    (valid : ∀ c ∈ W, validColumn c = true) :
    Walk (maskedEdge W free) (fun _ => 0) W (goal W free) := by
  sorry

theorem prefix_count {b : ℕ} (m : ℕ) (len : Fin b → ℕ) :
    Fintype.card (Fin (m + 1) × ((i : Fin b) → Fin (len i + 1))) =
      (m + 1) * ∏ i, (len i + 1) := by
  sorry

theorem expected_stage_gain {n : ℕ} (W A : Aln n) (free : Finset (Fin n))
    (outside : ℕ) (R : List (RefSample n))
    (valid : ∀ c ∈ W, validColumn c = true)
    (opt : ∀ Y, masked W Y free →
      (Y.map (collectReward outside R)).sum ≤ (A.map (collectReward outside R)).sum) :
    expectedScore outside R W ≤ expectedScore outside R A := by
  sorry

theorem shared_type_likelihood {d r : ℕ} (prior : Fin d → ℚ)
    (like : Fin r → Fin d → ℚ) (positive : ∀ s, 0 < prior s)
    (nonzero : ∀ i, externalMarginal prior like i ≠ 0) :
    sharedFactor prior (post prior like) =
      (∑ s, prior s * ∏ i, like i s) / (∏ i, externalMarginal prior like i) := by
  sorry

theorem rectangular_gain {n : ℕ} (q lo hi : Col n → ℚ) (old new : Finset (Col n))
    (bounds : ∀ c, lo c ≤ q c ∧ q c ≤ hi c) :
    lowerGain lo hi old new ≤ scoreSum q new - scoreSum q old := by
  sorry

theorem rectangular_gain_as_path_weight {n : ℕ} (lo hi : Col n → ℚ)
    (old new : Finset (Col n)) :
    lowerGain lo hi old new =
      scoreSum (candidateWeight lo hi old) new - scoreSum hi old := by
  sorry

theorem normalization_reversal :
    collectReward 0 reversalRefs (two (some 1) (some 1)) = 1/5 ∧
      collectReward 0 reversalRefs (two (some 2) (some 1)) = 2/5 ∧
      totalMass reversalRefs = 1 := by
  sorry

end CoreColumnsChallenge
