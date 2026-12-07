module

public import BionjCherryGls.Defs

@[expose] public section

open scoped BigOperators

namespace BionjCherryGlsChallenge

theorem small_length_exponential_overlap {P E : Type} [DecidableEq E]
    (paths : P → Finset E) (length : E → ℝ) (p q : P) :
    overlap paths (exponentialRho length) p q =
      Real.exp (4 * ∑ e ∈ paths p ∩ paths q, length e) - 1 := by
  simp only [overlap, exponentialRho, ← Real.exp_sum, Finset.mul_sum]

private theorem covariance_pushforward {P E : Type} [Fintype P] [Fintype E]
    [DecidableEq E] (X : Matrix P E ℝ) (A : Matrix E E ℝ) (F : Matrix E P ℝ)
    (hf : F * X = 1) : F * (X * A * X.transpose) * F.transpose = A := by
  have hft : X.transpose * F.transpose = 1 := by
    rw [← Matrix.transpose_mul, hf, Matrix.transpose_one]
  calc
    _ = (F * X) * A * (X.transpose * F.transpose) := by simp only [Matrix.mul_assoc]
    _ = _ := by simp [hf, hft]

theorem first_order_unbiased_fits_have_same_covariance {P E : Type}
    [Fintype P] [Fintype E] [DecidableEq E] (X : Matrix P E ℝ) (A : Matrix E E ℝ)
    (L M : Matrix E P ℝ) (left : L * X = 1) (right : M * X = 1) :
    L * (X * A * X.transpose) * L.transpose = A ∧
      (L - M) * (X * A * X.transpose) * (L - M).transpose = 0 := by
  refine ⟨covariance_pushforward X A L left, ?_⟩
  have hz : (L - M) * X = 0 := by rw [Matrix.sub_mul, left, right, sub_self]
  calc
    _ = ((L - M) * X) * A * (X.transpose * (L - M).transpose) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by simp [hz]

theorem cherry_weight_minimizes_variance (qLeft qRight : ℝ)
    (left : 0 < qLeft) (right : 0 < qRight) :
    mixingLoss qLeft qRight (mix qLeft qRight) = addedVariance qLeft qRight ∧
      ∀ a, mixingLoss qLeft qRight a - addedVariance qLeft qRight =
        (qLeft + qRight) * (a - mix qLeft qRight)^2 := by
  have h := (add_pos left right).ne'
  constructor
  · unfold mixingLoss mix addedVariance
    field_simp [h]
    <;> ring
  · intro a
    unfold mixingLoss mix addedVariance
    field_simp [h]
    <;> ring

theorem mean_column_covariance_preserves_blue {P E : Type} [Fintype P] [Fintype E]
    [DecidableEq E] (X : Matrix P E ℝ) (C : Matrix P P ℝ) (B : Matrix E E ℝ)
    (F : Matrix E P ℝ) :
    isBlue X C F ↔ isBlue X (C + X * B * X.transpose) F := by
  have hcov (H : Matrix E P ℝ) (hH : H * X = 1) :
      H * (C + X * B * X.transpose) * H.transpose = H * C * H.transpose + B := by
    rw [Matrix.mul_add, Matrix.add_mul, covariance_pushforward X B H hH]
  constructor
  · intro ⟨hf, hmin⟩
    refine ⟨hf, fun G hg => ?_⟩
    rw [hcov G hg, hcov F hf, add_sub_add_right_eq_sub]
    exact hmin G hg
  · intro ⟨hf, hmin⟩
    refine ⟨hf, fun G hg => ?_⟩
    have h := hmin G hg
    rwa [hcov G hg, hcov F hf, add_sub_add_right_eq_sub] at h

theorem rooted_child_variance_rule (varianceLeft varianceRight : ℝ)
    (left : 0 < varianceLeft) (right : 0 < varianceRight) :
    (∀ a, varianceLeft * varianceRight / (varianceLeft + varianceRight) ≤
      mixingLoss varianceLeft varianceRight a) ∧
    mixingLoss varianceLeft varianceRight (mix varianceLeft varianceRight) =
      varianceLeft * varianceRight / (varianceLeft + varianceRight) := by
  obtain ⟨hm, ht⟩ := cherry_weight_minimizes_variance varianceLeft varianceRight left right
  refine ⟨fun a => ?_, hm⟩
  change addedVariance varianceLeft varianceRight ≤ mixingLoss varianceLeft varianceRight a
  rw [← sub_nonneg, ht]
  positivity

theorem reverse_cherry_recovers_the_three_lengths (a i j e : ℝ) :
    backtrack a (i + j) (i - j) (e + a * i + (1 - a) * j) = (i, j, e) := by
  simp only [backtrack, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem quartet_improves_the_bionj_limb_variance :
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![66/5, 33/10; 33/10, 33/5]
    let uniform : Fin 2 → ℝ := ![1/2, 1/2]
    let best : Fin 2 → ℝ := ![1/4, 3/4]
    weightsBlue C best ∧
      (bilinear C uniform uniform - bilinear C best best) / 4 = 33/160 := by
  dsimp
  refine ⟨⟨by norm_num [Fin.sum_univ_two], ?_⟩, ?_⟩
  · intro v hv
    simp only [Fin.sum_univ_two] at hv
    have hv₁ : v 1 = 1 - v 0 := by linarith
    simp [bilinear, Fin.sum_univ_two, hv₁]
    nlinarith only [sq_nonneg (v 0 - (1/4 : ℝ))]
  · norm_num [bilinear, Fin.sum_univ_two]

theorem reverse_cherry_covariance_diagonal (a s d h t j : ℝ) :
    let C : Matrix (Fin 3) (Fin 3) ℝ := !![s, h, j; h, d, 0; j, 0, t]
    let output := reverseChart a * C * (reverseChart a).transpose
    backtrackVariances a s d h t j = (output 0 0, output 1 1, output 2 2) := by
  dsimp
  simp [backtrackVariances, reverseChart, Matrix.mul_apply, Fin.sum_univ_three]
  constructor
  · ring
  constructor <;> ring

end BionjCherryGlsChallenge
