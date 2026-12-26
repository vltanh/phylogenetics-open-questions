module

public import BSPRRadius.Main

@[expose] public section

open scoped BigOperators

namespace BSPRRadiusChallenge

open BSPRRadius Filter Topology

noncomputable section

/-- Lemma 2. The two geometric sums in the positive-mass calculation. -/
theorem path_positive_mass (k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ Finset.Icc 1 k, outsideIncrease j) = primaryMass k ∧
    movedIncrease k = secondaryMass k :=
  BSPRRadius.path_positive_mass k hk

/-- Lemma 3. Outside-pair triangle slack gives the true-score gain after
canceling pendant shifts and splitting by ports. -/
theorem stem_gain (k : ℕ) (hk : 1 ≤ k) (w : ℝ) (s d₀ : ℕ → ℝ)
    (slack : ∀ j ∈ Finset.Icc 1 k, 2 * w ≤ s 0 + s j - d₀ j) :
    2 * w * primaryMass k ≤
      ∑ j ∈ Finset.Icc 1 k, outsideIncrease j * (s 0 + s j - d₀ j) :=
  BSPRRadius.stem_gain k hk w s d₀ slack

/-- Inequality (1) and its strict one-move threshold. -/
theorem one_move_radius {Pair : Type*} [Fintype Pair]
    (k : ℕ) (hk : 1 ≤ k) (w ε : ℝ) (hw : 0 < w)
    (δ truth observed : Pair → ℝ)
    (mass : lOne δ = 2 * (2 * primaryMass k + secondaryMass k))
    (gain : 2 * w * primaryMass k ≤ scoreGain δ truth)
    (error : ∀ p, |observed p - truth p| ≤ ε) :
    2 * w * primaryMass k - 2 * ε * (2 * primaryMass k + secondaryMass k)
        ≤ scoreGain δ observed ∧
      (ε < w * radius k → 0 < scoreGain δ observed) :=
  BSPRRadius.one_move_radius k hk w ε hw δ truth observed mass gain error

/-- Scalar inequalities in Theorem 1. -/
theorem radius_bounds (k l : ℕ) (hk : 1 ≤ k) (hkl : k ≤ l) :
    1 / 3 < radius l ∧ radius l ≤ radius k ∧ radius k ≤ 1 / 2 :=
  BSPRRadius.radius_bounds k l hk hkl

/-- Theorem 1, finite search reduction. The move hypothesis is supplied by
the common-cherry graph step and Lemmas 2 and 3. -/
theorem global_finite_radius {Tree : Type*} [Fintype Tree]
    (n : ℕ) (hn : 4 ≤ n) (f ε : ℝ) (hf : 0 < f)
    (truth : Tree) (spr : Tree → Tree → Prop) (score : Tree → ℝ)
    (moves : ∀ t, t ≠ truth → ∃ u k w,
      spr t u ∧ 1 ≤ k ∧ k ≤ n - 3 ∧ f ≤ w ∧
      (ε < w * radius k → score u < score t))
    (error : ε < f * radius (n - 3)) :
    ∀ t, LocallyOptimal spr score t ↔ t = truth :=
  BSPRRadius.global_finite_radius n hn f ε hf truth spr score moves error

/-- Proposition 4. A perturbation along the signs of the signed masses
attains the norm penalty. The true metric realizing equality is in the paper. -/
theorem sharp_disturbance {Pair : Type*} [Fintype Pair]
    (δ truth : Pair → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ observed : Pair → ℝ, (∀ p, |observed p - truth p| ≤ ε) ∧
      scoreGain δ observed = scoreGain δ truth - ε * lOne δ :=
  BSPRRadius.sharp_disturbance δ truth ε hε

/-- Lemma 5. The geometry provides an internal cut expansion after
pendant terms have canceled. The exact verifier supplies these hypotheses
for one neighbor per wrong tree through twelve taxa. -/
theorem robust_neighbor {Pair Edge : Type*} [Fintype Pair] [Fintype Edge]
    (δ truth observed : Pair → ℝ) (cutMass length : Edge → ℝ) (f ε : ℝ)
    (hf : 0 < f) (edgeExpansion : scoreGain δ truth = ∑ e, length e * cutMass e)
    (shortest : ∀ e, f ≤ length e) (cutNonneg : ∀ e, 0 ≤ cutMass e)
    (margin : lOne δ ≤ 2 * ∑ e, cutMass e) (massPos : 0 < lOne δ)
    (errors : ∀ p, |observed p - truth p| ≤ ε) (error : ε < f / 2) :
    0 < scoreGain δ observed :=
  BSPRRadius.robust_neighbor δ truth observed cutMass length f ε hf edgeExpansion shortest cutNonneg margin massPos errors error

/-- The midpoint used in Theorem 6, applied to two distinct unit-edge trees. -/
theorem midpoint_upper_bound {Pair : Type*}
    (a b : Pair → ℝ) (difference : ∀ p, |a p - b p| ≤ 1) :
    ∀ p, |(a p + b p) / 2 - a p| ≤ 1 / 2 ∧
      |(a p + b p) / 2 - b p| ≤ 1 / 2 :=
  BSPRRadius.midpoint_upper_bound a b difference

/-- Lemma 7. A common scalar shift disappears from the post-reduction error. -/
theorem convex_reduction_preserves_error (a b estA estB «λ» c ε : ℝ)
    (nonneg : 0 ≤ «λ») (atMostOne : «λ» ≤ 1)
    (errorA : |estA - a| ≤ ε) (errorB : |estB - b| ≤ ε) :
    |(«λ» * estA + (1 - «λ») * estB - c) -
      («λ» * a + (1 - «λ») * b - c)| ≤ ε :=
  BSPRRadius.convex_reduction_preserves_error a b estA estB «λ» c ε nonneg atMostOne errorA errorB

theorem joint_bounds (k K : ℕ) (hk : 4 ≤ k) (hK : k ≤ K) :
    radius K < finiteRadius K ∧ finiteRadius K ≤ jointRadius k ∧ finiteRadius K ≤ radius 3 :=
  BSPRRadius.joint_bounds k K hk hK

theorem opposite_ports (k : ℕ) (hk : 4 ≤ k) :
    let i := (k+1)/2 + 1
    1 ≤ i ∧ i < k ∧
      (1/2 : ℝ)^(i+1) - (1/2 : ℝ)^(k-i+2) ≤ -cancellation k ∧
      (1/2 : ℝ)^(i+1) - (1/2 : ℝ)^(i+2) = cancellation k :=
  BSPRRadius.opposite_ports k hk

theorem paired_norm {P : Type*} [Fintype P] (a b : P → ℝ) (c : ℝ) (p q : P)
    (ne : p ≠ q) (ap : a p ≤ -c) (bp : b p = c)
    (aq : a q = c) (bq : b q ≤ -c) :
    lOne (fun i => a i + b i) ≤ lOne a + lOne b - 4*c :=
  BSPRRadius.paired_norm a b c p q ne ap bp aq bq

theorem joint_improvement {P : Type*} [Fintype P] (k : ℕ) (hk : 4 ≤ k)
    (w ε : ℝ) (a b truth observed : P → ℝ)
    (ma : lOne a = 2 * (2 * primaryMass k + secondaryMass k))
    (mb : lOne b = lOne a)
    (ga : 2 * w * primaryMass k ≤ scoreGain a truth)
    (gb : 2 * w * primaryMass k ≤ scoreGain b truth)
    (p q : P) (ne : p ≠ q)
    (ap : a p ≤ -cancellation k) (bp : b p = cancellation k)
    (aq : a q = cancellation k) (bq : b q ≤ -cancellation k)
    (error : ∀ i, |observed i - truth i| ≤ ε)
    (small : ε < w * jointRadius k) :
    0 < scoreGain a observed ∨ 0 < scoreGain b observed :=
  BSPRRadius.joint_improvement k hk w ε a b truth observed ma mb ga gb p q ne ap bp aq bq error small

theorem joint_finite_radius {Tree : Type*} [Fintype Tree]
    (K : ℕ) (hK : 4 ≤ K) (f ε : ℝ) (hf : 0 < f)
    (truth : Tree) (spr : Tree → Tree → Prop) (score : Tree → ℝ)
    (moves : ∀ t, t ≠ truth → ∃ k w, 1 ≤ k ∧ k ≤ K ∧ f ≤ w ∧
      (ε < w * (if k < 4 then radius k else jointRadius k) →
        ∃ u, spr t u ∧ score u < score t))
    (error : ε < f * finiteRadius K) :
    ∀ t, LocallyOptimal spr score t ↔ t = truth :=
  BSPRRadius.joint_finite_radius K hK f ε hf truth spr score moves error

theorem radius_limits :
    Tendsto radius atTop (𝓝 (1/3)) ∧ Tendsto finiteRadius atTop (𝓝 (1/3)) :=
  BSPRRadius.radius_limits

end
end BSPRRadiusChallenge
