module

public import BSPRRadius.Defs

@[expose] public section

open scoped BigOperators

namespace BSPRRadiusChallenge

open BSPRRadius

noncomputable section

/-- Lemma 2. The two geometric sums in the positive-mass calculation. -/
theorem path_positive_mass (k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ Finset.Icc 1 k, outsideIncrease j) = primaryMass k ∧
    movedIncrease k = secondaryMass k := by
  sorry

/-- Lemma 3. Outside-pair triangle slack gives the true-score gain after
canceling pendant shifts and splitting by ports. -/
theorem stem_gain (k : ℕ) (hk : 1 ≤ k) (w : ℝ) (s d₀ : ℕ → ℝ)
    (slack : ∀ j ∈ Finset.Icc 1 k, 2 * w ≤ s 0 + s j - d₀ j) :
    2 * w * primaryMass k ≤
      ∑ j ∈ Finset.Icc 1 k, outsideIncrease j * (s 0 + s j - d₀ j) := by
  sorry

/-- Inequality (1) and its strict one-move threshold. -/
theorem one_move_radius {Pair : Type*} [Fintype Pair]
    (k : ℕ) (hk : 1 ≤ k) (w ε : ℝ) (hw : 0 < w)
    (δ truth observed : Pair → ℝ)
    (mass : lOne δ = 2 * (2 * primaryMass k + secondaryMass k))
    (gain : 2 * w * primaryMass k ≤ scoreGain δ truth)
    (error : ∀ p, |observed p - truth p| ≤ ε) :
    2 * w * primaryMass k - 2 * ε * (2 * primaryMass k + secondaryMass k)
        ≤ scoreGain δ observed ∧
      (ε < w * radius k → 0 < scoreGain δ observed) := by
  sorry

/-- Scalar inequalities in Theorem 1. -/
theorem radius_bounds (k l : ℕ) (hk : 1 ≤ k) (hkl : k ≤ l) :
    1 / 3 < radius l ∧ radius l ≤ radius k ∧ radius k ≤ 1 / 2 := by
  sorry

/-- Theorem 1, finite search reduction. The move hypothesis is supplied by
the common-cherry graph step and Lemmas 2 and 3. -/
theorem global_finite_radius {Tree : Type*} [Fintype Tree]
    (n : ℕ) (hn : 4 ≤ n) (f ε : ℝ) (hf : 0 < f)
    (truth : Tree) (spr : Tree → Tree → Prop) (score : Tree → ℝ)
    (moves : ∀ t, t ≠ truth → ∃ u k w,
      spr t u ∧ 1 ≤ k ∧ k ≤ n - 3 ∧ f ≤ w ∧
      (ε < w * radius k → score u < score t))
    (error : ε < f * radius (n - 3)) :
    ∀ t, LocallyOptimal spr score t ↔ t = truth := by
  sorry

/-- Proposition 4. A perturbation along the signs of the signed masses
attains the norm penalty. The true metric realizing equality is in the paper. -/
theorem sharp_disturbance {Pair : Type*} [Fintype Pair]
    (δ truth : Pair → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ observed : Pair → ℝ, (∀ p, |observed p - truth p| ≤ ε) ∧
      scoreGain δ observed = scoreGain δ truth - ε * lOne δ := by
  sorry

/-- Lemma 5. The geometry provides an internal cut expansion after
pendant terms have canceled. The exact verifier supplies these hypotheses
for one neighbor per wrong tree through eight taxa. -/
theorem robust_neighbor {Pair Edge : Type*} [Fintype Pair] [Fintype Edge]
    (δ truth observed : Pair → ℝ) (cutMass length : Edge → ℝ) (f ε : ℝ)
    (hf : 0 < f) (edgeExpansion : scoreGain δ truth = ∑ e, length e * cutMass e)
    (shortest : ∀ e, f ≤ length e) (cutNonneg : ∀ e, 0 ≤ cutMass e)
    (margin : lOne δ ≤ 2 * ∑ e, cutMass e) (massPos : 0 < lOne δ)
    (errors : ∀ p, |observed p - truth p| ≤ ε) (error : ε < f / 2) :
    0 < scoreGain δ observed := by
  sorry

/-- The midpoint used in Theorem 6, applied to two distinct unit-edge trees. -/
theorem midpoint_upper_bound {Pair : Type*}
    (a b : Pair → ℝ) (difference : ∀ p, |a p - b p| ≤ 1) :
    ∀ p, |(a p + b p) / 2 - a p| ≤ 1 / 2 ∧
      |(a p + b p) / 2 - b p| ≤ 1 / 2 := by
  sorry

/-- Lemma 7. A common scalar shift disappears from the post-reduction error. -/
theorem convex_reduction_preserves_error (a b estA estB «λ» c ε : ℝ)
    (nonneg : 0 ≤ «λ») (atMostOne : «λ» ≤ 1)
    (errorA : |estA - a| ≤ ε) (errorB : |estB - b| ≤ ε) :
    |(«λ» * estA + (1 - «λ») * estB - c) -
      («λ» * a + (1 - «λ») * b - c)| ≤ ε := by
  sorry

end
end BSPRRadiusChallenge
