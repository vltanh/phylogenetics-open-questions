module
public import LikelihoodPadding.Defs

@[expose] public section

namespace LikelihoodPadding

open scoped BigOperators

variable {r n v s : ℕ}

/-- Lemma 2, scalar consequences of the competitive padding likelihood. -/
theorem padding_product_and_mass (hr : 0 < r) (π a : State r → ℝ)
    (πdist : ProbabilityVector π) (πpos : ∀ i, 0 < π i) (apos : ∀ i, 0 < a i)
    (aMass : (∑ i, a i) ≤ 1) (b : ℝ) (bpos : 0 ≤ b)
    (stable : (∀ i, π i = 1 / (r : ℝ)) ∨ (∀ i, a i ≤ π i))
    (competitive : Real.log (∏ i, π i) - Real.log (∏ i, a i) ≤ b) :
    (∏ i, π i) * Real.exp (-b) ≤ (∏ i, a i) ∧ 1 - b ≤ ∑ i, a i := by
  sorry

/-- Lemma 2, determinant lower bound through a nonnegative perturbation. -/
theorem pair_determinant_lower (a : State r → ℝ) (remainder : MatrixR r)
    (J : MatrixR r) (D b : ℝ) (Dpos : 0 < D) (bpos : 0 ≤ b)
    (apos : ∀ i, 0 ≤ a i) (rpos : ∀ i j, 0 ≤ remainder i j)
    (decompose : J = Matrix.diagonal a + remainder)
    (rows : ∀ i, ∑ j, J i j ≤ 1)
    (small : (∑ i, ∑ j, remainder i j) ≤ b)
    (product : D * Real.exp (-b) ≤ ∏ i, a i) :
    D * (1 - (1 + D⁻¹) * b) ≤ J.det := by
  sorry

/-- Lemma 3, each almost-maximal stochastic determinant supplies a permutation. -/
theorem near_permutation (P : MatrixR r) (stochastic : Stochastic P)
    (η : ℝ) (hη : 0 ≤ η) (small : η < 1/5)
    (large : 1 - η ≤ |P.det|) :
    ∃ σ : Equiv.Perm (State r), ∀ i, 1 - 2*η ≤ P i (σ i) := by
  sorry

/-- Lemma 3, agreement of preferred leaf labels and removal of edge permutations.
    `separation` supplies the probability of following the preferred path in the tree. -/
theorem leaf_gauge_agreement (M : MarkovMechanism r n v s)
    (preferred : Fin s → Equiv.Perm (State r)) (prefix : Fin v → Equiv.Perm (State r))
    (anchor : Fin n) (η b D : ℝ) (ηpos : 0 ≤ η) (Dpos : 0 < D)
    (ηsmall : η < 1 / 5) (pathBound : 4 * (s : ℝ) * η ≤ 1 / 2) (bsmall : b < D / 4)
    (rootMass : ∀ i, D * (1 - η) ≤ M.rootMass i)
    (chosen : ∀ e i, 1 - 2*η ≤ M.matrix e i (preferred e i))
    (composition : ∀ e, prefix (M.dst e) = (prefix (M.src e)).trans (preferred e))
    (offdiag : Fin n → Fin n → ℝ) (pairMass : ∀ x y, offdiag x y ≤ b)
    (separation : ∀ x y i, prefix (M.leaf x) i ≠ prefix (M.leaf y) i →
      M.rootMass i * (1 - 4 * (s : ℝ) * η) ≤ offdiag x y) :
    let g := fun w => labelGauge (prefix w) (prefix (M.leaf anchor))
    (∀ x, g (M.leaf x) = Equiv.refl _) ∧
    (∀ e i j, i ≠ j → relabelMatrix (M.matrix e) (g (M.src e)) (g (M.dst e)) i j ≤ 2 * η) := by
  sorry

/-- Section 3, the finite assignment-count bound and the geometric envelope. -/
theorem extension_probability_bound (changes : ℕ) (δ p : ℝ)
    (hδ : 0 ≤ δ) (small : (s : ℝ) * ((r - 1 : ℕ) : ℝ) * δ ≤ 1/2)
    (probabilityBound : p ≤
      ∑ j ∈ Finset.Icc changes s,
        (r : ℝ) * (Nat.choose s j : ℝ) * (((r - 1 : ℕ) : ℝ) * δ) ^ j) :
    p ≤ 2 * (r : ℝ) * ((s : ℝ) * ((r - 1 : ℕ) : ℝ) * δ) ^ changes := by
  sorry

/-- Equation (4), lifting the pointwise estimates and witness to the optimized score. -/
theorem two_sided_score_transfer {Parameter : Type} (allowed : Set Parameter) (loss : Parameter → ℝ)
    (scale changes ε lowerPenalty upperPenalty : ℝ)
    (lowerBudget : lowerPenalty ≤ ε * changes * scale)
    (upperBudget : upperPenalty ≤ ε * changes * scale)
    (lower : ∀ θ ∈ allowed, changes * scale - lowerPenalty ≤ loss θ)
    (upperWitness : ∃ θ ∈ allowed, loss θ ≤ changes * scale + upperPenalty) :
    (1 - ε) * changes * scale ≤ sInf (loss '' allowed) ∧
      sInf (loss '' allowed) ≤ (1 + ε) * changes * scale := by
  sorry

/-- Theorem 1, the score separation for the rational threshold of Equation (1).
    Log-score comparisons concern positive model likelihoods. -/
theorem rational_gap_separation {Parameter : Type} (lossProbability : Parameter → ℝ)
    (N k S a : ℕ) (D minRoot p d : ℚ) (ε gap : ℝ)
    (thresholdPositive : 0 < threshold r N k S a D minRoot p d)
    (scaledGap : (1 + ε) * (a : ℝ) * Real.log (N : ℝ) <
      (1 - ε) * (1 + gap) * (a : ℝ) * Real.log (N : ℝ))
    (thresholdCost : -Real.log (threshold r N k S a D minRoot p d : ℝ) +
      (N : ℝ) * Real.log (D : ℝ) ≤ (1 + ε) * (a : ℝ) * Real.log (N : ℝ))
    (noLower : ∀ θ, 0 < lossProbability θ →
      (1 - ε) * (1 + gap) * (a : ℝ) * Real.log (N : ℝ) ≤
        -Real.log (lossProbability θ) + (N : ℝ) * Real.log (D : ℝ)) :
    ∀ θ, lossProbability θ < (threshold r N k S a D minRoot p d : ℝ) := by
  sorry

end LikelihoodPadding
