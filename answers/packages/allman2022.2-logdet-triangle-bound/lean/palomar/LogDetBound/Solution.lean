import LogDetBound.Main

namespace LogDetBoundChallenge

open LogDetBound Matrix
open scoped BigOperators

noncomputable section

theorem score_second_moment {ι : Type*} [Fintype ι] [DecidableEq ι] {A B D : Mat ι} {n : ℕ}
    (L : ReplicateLaw A B D n) (x y : ι → ℝ) :
    expect L.weight (fun ω => replicateScore n x y ω ^ 2) =
      (n : ℝ) ^ 2 * blockForm A B D x y +
      (n : ℝ) * (bilinear D x x - bilinear A x x) := by
  exact LogDetBound.score_second_moment L x y

theorem replicated_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι] {A B D : Mat ι} (h : Replicable A B D) :
    A.IsHermitian ∧ D.IsHermitian := by
  exact LogDetBound.replicated_symmetric h

theorem replicated_block_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {A B D : Mat ι} (h : Replicable A B D) :
    (Matrix.fromBlocks A B Bᴴ D).PosSemidef := by
  exact LogDetBound.replicated_block_posSemidef h

theorem replicated_schur_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (h : Replicable A B (Matrix.diagonal p)) :
    (A - B * (Matrix.diagonal p)⁻¹ * Bᴴ).PosSemidef := by
  exact LogDetBound.replicated_schur_posSemidef hp h

theorem replicated_principal_minor_nonnegative {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (h : Replicable A B (Matrix.diagonal p))
    (s : Finset ι) :
    0 ≤ ((A - B * (Matrix.diagonal p)⁻¹ * Bᴴ).submatrix
      ((↑) : s → ι) ((↑) : s → ι)).det := by
  exact LogDetBound.replicated_principal_minor_nonnegative hp h s

theorem replicated_determinant_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hB : B.det ≠ 0)
    (h : Replicable A B (Matrix.diagonal p)) :
    B.det ^ 2 ≤ A.det * (Matrix.diagonal p).det := by
  exact LogDetBound.replicated_determinant_bound hp hB h

theorem replicated_det_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hB : 0 < B.det)
    (h : Replicable A B (Matrix.diagonal p)) : 0 < A.det := by
  exact LogDetBound.replicated_det_pos hp hB h

theorem replicated_logDet_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hB : 0 < B.det)
    (h : Replicable A B (Matrix.diagonal p)) :
    logDet p A ≤ 2 * logDet p B := by
  exact LogDetBound.replicated_logDet_bound hp hB h

theorem normalized_sister_le_half {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hB : 0 < B.det)
    (h : Replicable A B (Matrix.diagonal p))
    (hden : 0 < logDet p A + 2 * logDet p B) :
    normalizedSister p A B ≤ 1 / 2 := by
  exact LogDetBound.normalized_sister_le_half hp hB h hden

theorem beyond_half_not_replicable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hB : 0 < B.det)
    (hden : 0 < logDet p A + 2 * logDet p B)
    (hlarge : 1 / 2 < normalizedSister p A B) :
    ¬Replicable A B (Matrix.diagonal p) := by
  exact LogDetBound.beyond_half_not_replicable hp hB hden hlarge

end
end LogDetBoundChallenge
