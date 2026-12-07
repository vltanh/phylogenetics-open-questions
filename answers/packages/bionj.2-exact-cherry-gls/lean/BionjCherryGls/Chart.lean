module

public import BionjCherryGls.Defs

@[expose] public section

open scoped BigOperators Matrix

namespace BionjCherryGlsChallenge

private theorem bilinear_dot {P : Type} [Fintype P] (C : Matrix P P ℝ) (x y : P → ℝ) :
    bilinear C x y = x ⬝ᵥ (C *ᵥ y) := by
  simp only [bilinear, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

private theorem change_covariance {P Q : Type} [Fintype P] [Fintype Q]
    (M : Matrix Q P ℝ) (C : Matrix P P ℝ) (nonneg : psd C) :
    psd (M * C * M.transpose) := by
  intro v
  rw [bilinear_dot, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_transpose,
    ← bilinear_dot]
  exact nonneg (v ᵥ* M)

theorem invertible_charts_restore_blue {P E : Type} [Fintype P] [Fintype E]
    [DecidableEq P] [DecidableEq E] (X : Matrix P E ℝ) (C S R : Matrix P P ℝ)
    (U V : Matrix E E ℝ) (L : Matrix E P ℝ)
    (s₁ : R * S = 1) (_s₂ : S * R = 1) (h₁ : U * V = 1) (h₂ : V * U = 1)
    (reduced : isBlue (S * X * V) (S * C * S.transpose) L) :
    isBlue X C (V * L * S) := by
  obtain ⟨unbiased, optimum⟩ := reduced
  constructor
  · calc
      _ = (V * L * (S * X)) * (V * U) := by simp [h₂, Matrix.mul_assoc]
      _ = V * (L * (S * X * V)) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by simp [unbiased, h₂]
  · intro G hg
    let H := U * G * R
    have hH : H * (S * X * V) = 1 := by
      calc
        _ = U * (G * (R * S) * X) * V := by simp only [H, Matrix.mul_assoc]
        _ = 1 := by simp [s₁, hg, h₁]
    have hrestore : V * H * S = G := by
      calc
        _ = (V * U) * G * (R * S) := by simp only [H, Matrix.mul_assoc]
        _ = G := by simp [h₂, s₁]
    have cov (J : Matrix E P ℝ) :
        V * (J * (S * C * S.transpose) * J.transpose) * V.transpose =
          (V * J * S) * C * (V * J * S).transpose := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    have h := change_covariance V _ (optimum H hH)
    rwa [Matrix.mul_sub, Matrix.sub_mul, cov, cov, hrestore] at h

end BionjCherryGlsChallenge
