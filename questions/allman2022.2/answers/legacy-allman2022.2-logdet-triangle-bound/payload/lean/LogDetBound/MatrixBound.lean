import LogDetBound.Moments
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Star.Real

namespace LogDetBound

open Matrix
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma bilinear_single (A : Mat ι) (i j : ι) :
    bilinear A (Pi.single i 1) (Pi.single j 1) = A i j := by
  simp [bilinear]

theorem replicated_symmetric {A B D : Mat ι} (h : Replicable A B D) :
    A.IsHermitian ∧ D.IsHermitian := by
  obtain ⟨L⟩ := h 2 (by norm_num)
  have hA : ∀ i j, A i j = A j i := by
    intro i j
    have h₁ := L.within (0 : Fin 2) (1 : Fin 2) (Pi.single i 1) (Pi.single j 1)
    have h₂ := L.within (1 : Fin 2) (0 : Fin 2) (Pi.single j 1) (Pi.single i 1)
    simp only [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      ite_false, bilinear_single] at h₁ h₂
    rw [← h₁, ← h₂]
    apply Finset.sum_congr rfl
    intro ω _
    ring
  have hD : ∀ i j, D i j = D j i := by
    intro i j
    rw [← bilinear_single D i j, ← bilinear_single D j i,
      ← L.outside (Pi.single i 1) (Pi.single j 1),
      ← L.outside (Pi.single j 1) (Pi.single i 1)]
    apply Finset.sum_congr rfl
    intro ω _
    ring
  constructor
  · ext i j
    simpa only [conjTranspose_apply, star_trivial] using hA j i
  · ext i j
    simpa only [conjTranspose_apply, star_trivial] using hD j i

theorem replicated_block_posSemidef {A B D : Mat ι} (h : Replicable A B D) :
    (Matrix.fromBlocks A B Bᴴ D).PosSemidef := by
  obtain ⟨hA, hD⟩ := replicated_symmetric h
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact Matrix.IsHermitian.fromBlocks hA rfl hD
  · intro z
    have hn := replicated_block_nonnegative h (z ∘ Sum.inl) (z ∘ Sum.inr)
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) :=
      (Sum.elim_comp_inl_inr z).symm
    conv_rhs => rw [star_trivial, Matrix.fromBlocks_mulVec, hz]
    simpa only [blockForm, bilinear, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
      sumElim_dotProduct_sumElim, dotProduct_add,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.dotProduct_transpose_mulVec,
      two_mul, add_assoc, add_comm, add_left_comm] using hn

/-- Stronger than the determinant bound: an observable matrix inequality. -/
theorem replicated_schur_posSemidef {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (h : Replicable A B (Matrix.diagonal p)) :
    (A - B * (Matrix.diagonal p)⁻¹ * Bᴴ).PosSemidef := by
  have hd : (Matrix.diagonal p).PosDef := Matrix.posDef_diagonal_iff.mpr hp
  letI := hd.isUnit.invertible
  exact (Matrix.PosDef.fromBlocks₂₂ A B hd).mp (replicated_block_posSemidef h)

/-- Every principal minor supplies an exact rational compatibility certificate. -/
theorem replicated_principal_minor_nonnegative {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (h : Replicable A B (Matrix.diagonal p))
    (s : Finset ι) :
    0 ≤ ((A - B * (Matrix.diagonal p)⁻¹ * Bᴴ).submatrix
      ((↑) : s → ι) ((↑) : s → ι)).det := by
  exact ((replicated_schur_posSemidef hp h).submatrix ((↑) : s → ι)).det_nonneg

/-- Positive semidefinite domination of the identity implies determinant at
least one. This is the only spectral argument used below. -/
lemma one_le_det_of_sub_one_posSemidef {K : Mat ι} (h : (K - 1).PosSemidef) :
    1 ≤ K.det := by
  have hK : K.IsHermitian := by
    have hh := h.isHermitian.add (Matrix.isHermitian_one : (1 : Mat ι).IsHermitian)
    simpa only [sub_add_cancel] using hh
  have he : ∀ i, 1 ≤ hK.eigenvalues i := by
    intro i
    have hq := h.dotProduct_mulVec_nonneg (hK.eigenvectorBasis i)
    have hn : star (⇑(hK.eigenvectorBasis i)) ⬝ᵥ ⇑(hK.eigenvectorBasis i) = (1 : ℝ) := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        hK.eigenvectorBasis.orthonormal.1 i]
      norm_num
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      hK.mulVec_eigenvectorBasis, dotProduct_smul, hn] at hq
    simpa using hq
  rw [hK.det_eq_prod_eigenvalues]
  exact Finset.one_le_prod₀ fun i _ => he i

/-- A full determinant inequality for arbitrary finite-state replicated laws.
The cross-pattern matrix need not be symmetric. -/
theorem replicated_determinant_bound {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hB : B.det ≠ 0)
    (h : Replicable A B (Matrix.diagonal p)) :
    B.det ^ 2 ≤ A.det * (Matrix.diagonal p).det := by
  let D : Mat ι := Matrix.diagonal p
  let R : Mat ι := Matrix.diagonal (fun i => Real.sqrt (p i))
  let X : Mat ι := R * B⁻¹
  let K : Mat ι := X * A * Xᴴ
  have hR : Rᴴ = R := by simp [R, Matrix.diagonal_conjTranspose]
  have hRR : R * R = D := by
    dsimp [R, D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hp i).le
  have hDinv : D⁻¹ = Matrix.diagonal (fun i => (p i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    dsimp [D]
    rw [Matrix.diagonal_mul_diagonal]
    simp [(hp _).ne']
  have hRDR : R * D⁻¹ * Rᴴ = 1 := by
    rw [hR, hDinv]
    dsimp [R]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i => (Real.sqrt (p i) * (p i)⁻¹) * Real.sqrt (p i)) =
        (fun _ : ι => (1 : ℝ)) := by
      funext i
      calc
        _ = (Real.sqrt (p i) * Real.sqrt (p i)) * (p i)⁻¹ := by ring
        _ = 1 := by rw [Real.mul_self_sqrt (hp i).le, mul_inv_cancel₀ (hp i).ne']
    rw [hdiag, Matrix.diagonal_one]
  have hXB : X * B = R := by
    dsimp [X]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),
      Matrix.mul_one]
  have hcancel : X * (B * D⁻¹ * Bᴴ) * Xᴴ = 1 := by
    calc
      _ = (X * B) * D⁻¹ * (X * B)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hXB, hRDR]
  have hK : (K - 1).PosSemidef := by
    have hs := (replicated_schur_posSemidef hp h).mul_mul_conjTranspose_same X
    change (X * (A - B * D⁻¹ * Bᴴ) * Xᴴ).PosSemidef at hs
    simpa only [Matrix.mul_sub, Matrix.sub_mul, hcancel, K] using hs
  have hk := one_le_det_of_sub_one_posSemidef hK
  have hdetK : K.det = X.det ^ 2 * A.det := by
    dsimp [K]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    simp only [star_trivial]
    ring
  have hdetR : R.det ^ 2 = D.det := by
    have hh := congrArg Matrix.det hRR
    simpa only [Matrix.det_mul, pow_two] using hh
  have hdetXB : X.det * B.det = R.det := by
    have hh := congrArg Matrix.det hXB
    simpa only [Matrix.det_mul] using hh
  have hsquare : X.det ^ 2 * B.det ^ 2 = D.det := by
    calc
      _ = (X.det * B.det) ^ 2 := by ring
      _ = D.det := by rw [hdetXB, hdetR]
  rw [hdetK] at hk
  have hmul := mul_le_mul_of_nonneg_right hk (sq_nonneg B.det)
  change B.det ^ 2 ≤ A.det * D.det
  calc
    B.det ^ 2 ≤ (X.det ^ 2 * A.det) * B.det ^ 2 := by simpa using hmul
    _ = A.det * (X.det ^ 2 * B.det ^ 2) := by ring
    _ = A.det * D.det := by rw [hsquare]

end
end LogDetBound
