import SubtreeNet.Defs

open scoped BigOperators

namespace SubtreeNetChallenge

open SubtreeNet

noncomputable section

/-- Lemma 1, projection of a single split and the visibility condition. -/
theorem one_split_projection {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (A : Side n) (i j : Fin n) (hij : i ≠ j) :
    project m (fun R => crossingIndicator R A) i j =
      pendantShift m A i + pendantShift m A j + coefficient m A * cut A i j ∧
    0 ≤ pendantShift m A i ∧ 0 ≤ pendantShift m A j ∧
    (0 < coefficient m A ↔ m ≤ A.card ∨ m ≤ (opposite A).card) := by
  sorry

/-- Section 2, linearity yields the projected metric decomposition. -/
theorem projected_decomposition {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (w : Weights n) (i j : Fin n) (hij : i ≠ j) :
    project m (diversity w) i j =
      ∑ A : Side n, w A * (pendantShift m A i + pendantShift m A j +
        coefficient m A * cut A i j) := by
  sorry

/-- Section 2, any compatible pair-metric order admits the positive splits. -/
theorem compatible_order_transfer {n : ℕ} {w v : Weights n}
    (hw : splitWeights w) (hv : splitWeights v) (hc : circular w)
    (hpair : ∀ i j, pairMetric w i j = pairMetric v i j) (order : Order n)
    (hvord : ∀ A, v A ≠ 0 → admits order A) :
    ∀ A, w A ≠ 0 → admits order A := by
  sorry

/-- Section 2, a mixed difference isolates one projected split weight. -/
theorem mixed_boundary_inverse {n : ℕ} {w : Weights n}
    (hvalid : splitWeights w) (order : Order n)
    (hord : ∀ A, w A ≠ 0 → admits order A)
    {i j : Fin n} (hij : i < j)
    {A : Side n} (hA : splitSide A)
    (harc : A = arc order i j ∨ A = opposite (arc order i j)) :
    boundary (pairMetric w) (order i) (next order i) (order j) (next order j) =
      w A := by
  sorry

/-- Theorem 2, the mixed difference decodes an internal split of the raw table. -/
theorem raw_internal_inverse {n m : ℕ} (hn : 4 ≤ n) (hm : 2 ≤ m) (hmn : m < n)
    {w : Weights n} (hvalid : splitWeights w) (order : Order n)
    (hord : ∀ A, w A ≠ 0 → coefficient m A > 0 → admits order A)
    {i j : Fin n} (hij : i < j)
    {A : Side n} (hA : splitSide A) (hinternal : ¬ isPendant A)
    (harc : A = arc order i j ∨ A = opposite (arc order i j)) :
    boundary (project m (diversity w)) (order i) (next order i) (order j) (next order j) =
      coefficient m A * w A := by
  sorry

/-- Theorem 2, rank-one pendant inverse after removing the known internal terms. -/
theorem pendant_inverse {n : ℕ} (P K : ℝ) (hP : 0 < P) (hK : 0 ≤ K)
    (p r : Fin n → ℝ) (hr : ∀ i, r i = P * p i + K * (∑ j, p j) / 2) :
    let W := (∑ i, r i) / (P + (n : ℝ) * K / 2)
    (∑ i, p i) = W ∧ ∀ i, p i = (r i - K * W / 2) / P := by
  sorry

/-- Theorem 2, same-table fibers are exactly equality of canonical weights. -/
theorem canonical_fibers {n m : ℕ} (hn : 4 ≤ n) (hm : 2 ≤ m) (hmn : m < n)
    {w v : Weights n} (hw : splitWeights w) (hv : splitWeights v)
    (hcw : circular w) (hcv : circular v) :
    sameTable m w (canonical m w) ∧ splitWeights (canonical m w) ∧
      circular (canonical m w) ∧
      (sameTable m w v ↔ canonical m w = canonical m v) := by
  sorry

/-- Theorem 2, sharp universal threshold for recovering all weights. -/
theorem universal_identifiability {n m : ℕ} (hn : 4 ≤ n) (hm : 2 ≤ m)
    (hmn : m < n) :
    (∀ (w v : Weights n), splitWeights w → splitWeights v → circular w →
      circular v → sameTable m w v → w = v) ↔ 2 * m - 1 ≤ n := by
  sorry

/-- Theorem 3, sharp input norm of an unscaled projected mixed difference. -/
theorem sharp_boundary_error {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    {a a' b b' : Fin n} (haa : a ≠ a') (hab : a ≠ b) (hab' : a ≠ b')
    (ha'b : a' ≠ b) (ha'b' : a' ≠ b') (hbb : b ≠ b')
    (D : Side n → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    let error := fun E : Side n → ℝ =>
      |boundary (project m E) a a' b b' - boundary (project m D) a a' b b'|
    let bound := 2 * (Nat.choose (n - 4) (m - 2) : ℝ) * ε
    (∀ E, (∀ R, R.card = m → |E R - D R| ≤ ε) → error E ≤ bound) ∧
      (∃ E, (∀ R, R.card = m → |E R - D R| ≤ ε) ∧ error E = bound) := by
  sorry

end

end SubtreeNetChallenge
