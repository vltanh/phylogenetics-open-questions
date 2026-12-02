import BionjCherryGls.Defs

open scoped BigOperators

namespace BionjCherryGlsChallenge

theorem shared_overlap_is_positive_definite {P E : Type} [Fintype P] [DecidableEq E]
    (paths : P → Finset E) (rho : E → ℝ)
    (strict : ∀ e, 1 < rho e) (privateSubset : distinguishes paths) :
    pd (overlap paths rho) := by
  sorry

theorem small_length_exponential_overlap {P E : Type} [DecidableEq E]
    (paths : P → Finset E) (length : E → ℝ) (p q : P) :
    overlap paths (exponentialRho length) p q =
      Real.exp (4 * ∑ e ∈ paths p ∩ paths q, length e) - 1 := by
  sorry

theorem first_order_unbiased_fits_have_same_covariance {P E : Type}
    [Fintype P] [Fintype E] [DecidableEq E] (X : Matrix P E ℝ) (A : Matrix E E ℝ)
    (L M : Matrix E P ℝ) (left : L * X = 1) (right : M * X = 1) :
    L * (X * A * X.transpose) * L.transpose = A ∧
      (L - M) * (X * A * X.transpose) * (L - M).transpose = 0 := by
  sorry

theorem cherry_weight_minimizes_variance (qLeft qRight : ℝ)
    (left : 0 < qLeft) (right : 0 < qRight) :
    mixingLoss qLeft qRight (mix qLeft qRight) = addedVariance qLeft qRight ∧
      ∀ a, mixingLoss qLeft qRight a - addedVariance qLeft qRight =
        (qLeft + qRight) * (a - mix qLeft qRight)^2 := by
  sorry

theorem cherry_contrast_and_sum_covariances {K P E : Type} [Fintype K] [Fintype P]
    [DecidableEq K] [DecidableEq P] [DecidableEq E]
    (toward : K → Finset E) (remote : P → Finset E) (rho : E → ℝ)
    (qLeft qRight : ℝ) (denom : qLeft + qRight ≠ 0) (k l : K) :
    let C := overlap (cherryPath toward remote) (cherryRho qLeft qRight rho)
    let a := mix qLeft qRight
    bilinear C (contrastWeights k) (contrastWeights l) =
      (qLeft + qRight) * rootCovariance toward rho k l ∧
    bilinear C pairSumWeights pairSumWeights = qLeft + qRight + qLeft * qRight ∧
    bilinear C pairSumWeights (contrastWeights k) = qLeft - qRight ∧
    bilinear C pairSumWeights (mergedWeights a l) = 2 * addedVariance qLeft qRight ∧
    bilinear C (contrastWeights k) (mergedWeights a l) = 0 := by
  sorry

theorem reduced_distances_keep_overlap_model {K P E : Type} [Fintype K] [Fintype P]
    [DecidableEq K] [DecidableEq P] [DecidableEq E]
    (toward : K → Finset E) (remote : P → Finset E) (rho : E → ℝ) (stem : E)
    (qLeft qRight : ℝ) (denom : qLeft + qRight ≠ 0)
    (common : ∀ k, stem ∈ toward k) (excluded : ∀ p, stem ∉ remote p)
    (a b : K ⊕ P) :
    let C := overlap (cherryPath toward remote) (cherryRho qLeft qRight rho)
    let mixed := mix qLeft qRight
    let transform : K ⊕ P → CherryPair K P → ℝ := fun p =>
      p.elim (mergedWeights mixed) (fun q => pointWeights (.outside q))
    let newRho := fun e => if e = stem then rho e * (1 + addedVariance qLeft qRight) else rho e
    bilinear C (transform a) (transform b) =
      overlap (Sum.elim toward remote) newRho a b ∧
    (∀ k, bilinear C (contrastWeights k) (transform a) = 0) := by
  sorry

theorem mean_column_covariance_preserves_blue {P E : Type} [Fintype P] [Fintype E]
    [DecidableEq E] (X : Matrix P E ℝ) (C : Matrix P P ℝ) (B : Matrix E E ℝ)
    (F : Matrix E P ℝ) :
    isBlue X C F ↔ isBlue X (C + X * B * X.transpose) F := by
  sorry

theorem rooted_child_variance_rule (varianceLeft varianceRight : ℝ)
    (left : 0 < varianceLeft) (right : 0 < varianceRight) :
    (∀ a, varianceLeft * varianceRight / (varianceLeft + varianceRight) ≤
      mixingLoss varianceLeft varianceRight a) ∧
    mixingLoss varianceLeft varianceRight (mix varianceLeft varianceRight) =
      varianceLeft * varianceRight / (varianceLeft + varianceRight) := by
  sorry

theorem reverse_cherry_recovers_the_three_lengths (a i j e : ℝ) :
    backtrack a (i + j) (i - j) (e + a * i + (1 - a) * j) = (i, j, e) := by
  sorry

theorem quartet_improves_the_bionj_limb_variance :
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![66/5, 33/10; 33/10, 33/5]
    let uniform : Fin 2 → ℝ := ![1/2, 1/2]
    let best : Fin 2 → ℝ := ![1/4, 3/4]
    weightsBlue C best ∧
      (bilinear C uniform uniform - bilinear C best best) / 4 = 33/160 := by
  sorry

theorem separate_blocks_are_jointly_blue {P Q E F : Type} [Fintype P] [Fintype Q]
    [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
    (X₁ : Matrix P E ℝ) (X₂ : Matrix Q F ℝ) (C₁ : Matrix P P ℝ) (C₂ : Matrix Q Q ℝ)
    (L₁ : Matrix E P ℝ) (L₂ : Matrix F Q ℝ)
    (v₁ : psd C₁) (v₂ : psd C₂) (h₁ : isBlue X₁ C₁ L₁) (h₂ : isBlue X₂ C₂ L₂) :
    isBlue (diagBlocks X₁ X₂) (diagBlocks C₁ C₂) (diagBlocks L₁ L₂) := by
  sorry

theorem invertible_charts_restore_blue {P E : Type} [Fintype P] [Fintype E]
    [DecidableEq P] [DecidableEq E] (X : Matrix P E ℝ) (C S R : Matrix P P ℝ)
    (U V : Matrix E E ℝ) (L : Matrix E P ℝ)
    (s₁ : R * S = 1) (s₂ : S * R = 1) (h₁ : U * V = 1) (h₂ : V * U = 1)
    (reduced : isBlue (S * X * V) (S * C * S.transpose) L) :
    isBlue X C (V * L * S) := by
  sorry

theorem reverse_cherry_covariance_diagonal (a s d h t j : ℝ) :
    let C : Matrix (Fin 3) (Fin 3) ℝ := !![s, h, j; h, d, 0; j, 0, t]
    let output := reverseChart a * C * (reverseChart a).transpose
    backtrackVariances a s d h t j = (output 0 0, output 1 1, output 2 2) := by
  sorry

end BionjCherryGlsChallenge
