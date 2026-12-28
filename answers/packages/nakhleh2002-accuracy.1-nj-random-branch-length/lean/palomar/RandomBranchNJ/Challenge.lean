import RandomBranchNJ.Defs

open RandomBranchNJ
open scoped BigOperators

namespace RandomBranchNJChallenge

/-- Lemma 1, the population Gamma distance correction is an exact inverse. -/
theorem gamma_correction_inverts (a γ₁ γ₂ d : ℝ)
    (ha : 0 < a) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd : 0 ≤ d)
    (hunit : γ₁ / 2 + γ₂ / 4 = 1) :
    gammaCorrection a (gammaMode a γ₁ d) (gammaMode a γ₂ d) = d := by
  sorry

/-- Lemma 1, the deterministic Lipschitz step for the two corrected modes.
    Sampling concentration across sites is a manuscript bridge. -/
theorem gamma_correction_error (a ρ e s₁ s₂ empirical₁ empirical₂ : ℝ)
    (ha : 0 < a) (hρ : 0 < ρ)
    (h₁ : ρ / 2 ≤ min s₁ empirical₁) (h₂ : ρ / 2 ≤ min s₂ empirical₂)
    (he₁ : |s₁ - empirical₁| ≤ e) (he₂ : |s₂ - empirical₂| ≤ e) :
    |gammaCorrection a s₁ s₂ - gammaCorrection a empirical₁ empirical₂| ≤
      (3/4) * Real.rpow (ρ/2) (-1/a - 1) * e := by
  sorry

/-- Equation (3), the finite-set loss when NJ preserves all long splits.
    Individual edge preservation and the root-suppression charging map are external bridges. -/
theorem missing_splits_bounded {α : Type*} [DecidableEq α]
    (truth inferred short : Finset α)
    (hpreserved : ∀ x ∈ truth, x ∉ short → x ∈ inferred) :
    (truth \ inferred).card ≤ short.card := by
  sorry

/-- Lemma 2, the telescoping survival probability for a child-to-parent rank link.
    Uniform pair-choice is represented by the survival and selection factors. -/
theorem exact_rank_probability (n i j : ℕ) (hij : i < j) (hjn : j < n) :
    (∏ k ∈ Finset.Icc (n-j+2) (n-i), (((k-2 : ℕ) : ℚ) / k)) *
        (2 / ((n-j+1 : ℕ) : ℚ)) = parentProbability n i j := by
  sorry

/-- Lemma 2, summing each child's bounded probability of a near nonroot parent.
    The order-statistic count estimate is a manuscript bridge. -/
theorem cap_fixed_age_bound (n : ℕ) (hn : 5 ≤ n) (h : ℝ)
    (hh : 0 < h) (hh' : h ≤ 1/2) :
    (∑ k ∈ Finset.Icc 2 (n-1), min 1 (2 * ((n-2 : ℕ) : ℝ) * h / k)) +
      ((n-2 : ℕ) : ℝ) * h ≤ fixedAgeBound n h := by
  sorry

/-- Lemma 3, the moment generating function for the unnormalized crown age.
    Independence of exponential waiting times is a manuscript bridge. -/
theorem telescoping_crown_mgf (n : ℕ) (hn : 2 ≤ n) :
    (∏ k ∈ Finset.Icc 2 n, ((k : ℝ) / ((k-1 : ℕ) : ℝ))) = (n : ℝ) := by
  sorry

/-- Theorem 4, choosing a reciprocal-log normalized radius caps the short-edge budget.
    The constant lineage hazard is the probabilistic step in Lemma 3. -/
theorem normalized_radius_budget (n : ℕ) (hn : 5 ≤ n) (H ξ δ : ℝ)
    (hH : 0 < H) (hξ : 0 < ξ) (hξ' : ξ < 1) (hδ : 0 ≤ δ) :
    scaledWaitingBound n (H * δ / (2 * Real.log ((n : ℝ) / ξ))) H ξ ≤
      ((n-2 : ℕ) : ℝ) * (ξ + δ) := by
  sorry

/-- Lemma 5, a same-class pair is charged at most the inverse size at both endpoints.
    Distinct-class pairs have probability at most the inverse of the larger class. -/
theorem same_class_inverse_charge (u : ℝ) (hu : 2 ≤ u) :
    1 / (u - 1) ≤ 1 / u + 1 / u := by
  sorry

/-- Lemma 5, charging at most one unit to each occupied row class.
    Posterior permutation symmetry is a manuscript bridge. -/
theorem row_class_budget {X S : Type*} [Fintype X] [Fintype S]
    (row : X → S) (charged : Finset X) :
    (∑ x ∈ charged, 1 / (classSize row (row x) : ℝ)) ≤ (Fintype.card S : ℝ) := by
  sorry

/-- Theorem 6, induction step for the Yule--Harding cherry variance. -/
theorem cherry_variance_recurrence (n : ℝ) (hn : 5 ≤ n) :
    (1 - 4/n) * (2*n/45) + 2/9 = 2*(n+1)/45 := by
  sorry

/-- Theorem 6, reaching accuracy u requires many correct cherry calls
    on the high-probability true-cherry event. -/
theorem accurate_implies_retained_cherries (n u correct trueCount : ℝ)
    (hn : 5 ≤ n) (hu : 2/3 < u) (hu' : u ≤ 1)
    (hlower : (1/3 - (u-2/3)/2) * n ≤ trueCount)
    (hmissed : trueCount - correct ≤ (1-u) * (n-3)) :
    (u-2/3)/2 * n ≤ correct := by
  sorry

end RandomBranchNJChallenge
