import SubtreeNet.Defs

open scoped BigOperators

namespace SubtreeNet

noncomputable section

theorem one_split_projection {n m : ℕ} (hm : 2 ≤ m) (_hmn : m < n)
    (A : Side n) (i j : Fin n) (hij : i ≠ j) :
    project m (fun R => crossingIndicator R A) i j =
      pendantShift m A i + pendantShift m A j + coefficient m A * cut A i j ∧
    0 ≤ pendantShift m A i ∧ 0 ≤ pendantShift m A j ∧
    (0 < coefficient m A ↔ m ≤ A.card ∨ m ≤ (opposite A).card) := by
  sorry

theorem projected_decomposition {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (w : Weights n) (i j : Fin n) (hij : i ≠ j) :
    project m (diversity w) i j =
      ∑ A : Side n, w A * (pendantShift m A i + pendantShift m A j +
        coefficient m A * cut A i j) := by
  sorry

theorem pendant_inverse {n : ℕ} (P K : ℝ) (hP : 0 < P) (hK : 0 ≤ K)
    (p r : Fin n → ℝ) (hr : ∀ i, r i = P * p i + K * (∑ j, p j) / 2) :
    let W := (∑ i, r i) / (P + (n : ℝ) * K / 2)
    (∑ i, p i) = W ∧ ∀ i, p i = (r i - K * W / 2) / P := by
  sorry

theorem invisible_crosses {n m : ℕ} (hm : 2 ≤ m) (R A : Side n)
    (hR : R.card = m) (hA : coefficient m A = 0) : crosses R A := by
  sorry

theorem visibility_threshold {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (∀ A : Side n, splitSide A → 0 < coefficient m A) ↔ 2 * m - 1 ≤ n := by
  sorry

theorem boundary_kills_pendants {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (w : Weights n) {a a' b b' : Fin n}
    (hab : a ≠ b) (hab' : a ≠ b') (ha'b : a' ≠ b) (ha'b' : a' ≠ b') :
    boundary (project m (diversity w)) a a' b b' =
      ∑ A : Side n, w A * coefficient m A * boundary (cut A) a a' b b' := by
  sorry

theorem boundary_project_formula {n : ℕ} (m : ℕ) (D : Side n → ℝ)
    {a a' b b' : Fin n} (hab : a ≠ b) (hab' : a ≠ b')
    (ha'b : a' ≠ b) (ha'b' : a' ≠ b') :
    boundary (project m D) a a' b b' =
      ∑ R ∈ mSets n m, boundaryEntry R a a' b b' * D R := by
  sorry

theorem sharp_boundary_norm {n : ℕ} (m : ℕ) {a a' b b' : Fin n}
    (hab : a ≠ b) (hab' : a ≠ b') (ha'b : a' ≠ b) (ha'b' : a' ≠ b')
    (D : Side n → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    let error := fun E : Side n → ℝ =>
      |boundary (project m E) a a' b b' - boundary (project m D) a a' b b'|
    let bound := (∑ R ∈ mSets n m, |boundaryEntry R a a' b b'|) * ε
    (∀ E, (∀ R, R.card = m → |E R - D R| ≤ ε) → error E ≤ bound) ∧
      (∃ E, (∀ R, R.card = m → |E R - D R| ≤ ε) ∧ error E = bound) := by
  sorry

end
end SubtreeNet
