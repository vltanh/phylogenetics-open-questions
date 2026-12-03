import OrderedDisplays.Defs

open scoped BigOperators
set_option autoImplicit false

namespace OrderedDisplaysChallenge

open OrderedDisplays

/-- Lemma 1. The LCA path determines the unique smallest absolute exponential base. -/
theorem smallest_exponential_base {L : Type} [DecidableEq L]
    (t : Hierarchy L) (ht : Valid t) (i j : L) (hi : i ∈ labels t) (hj : j ∈ labels t)
    (hij : i ≠ j) :
    ∃ (B : Finset ℝ) (coefficient : ℝ → ℝ) (b : ℝ),
      B.card ≤ 2^depth t ∧ lcaBase i j t = some b ∧ b ∈ B ∧
      (∀ a ∈ B, a ≠ 0 ∧ coefficient a ≠ 0) ∧
      (∀ a ∈ B, a ≠ b → |b| < |a|) ∧
      ∀ k : ℕ, normalizedCross t i j k = ∑ a ∈ B, coefficient a * a^k := by
  sorry

/-- Theorem 1. Bounded-lag marginal and pair-law identification. -/
theorem finite_hierarchy_reconstruction {L : Type} [DecidableEq L]
    (s t : Hierarchy L) (hs : Valid s) (ht : Valid t)
    (d : ℕ) (hds : depth s ≤ d) (hdt : depth t ≤ d)
    (hm : ∀ i, marginal i s = marginal i t)
    (hj : ∀ (k : ℕ), k < 2 * 2^d → ∀ i j, joint k i j s = joint k i j t) :
    Same s t := by
  sorry

/-- Theorem 2. Figure S10 has matching marginals but different lag determinants. -/
theorem figure_S10_lag_separation (p q rho sigma rho' sigma' : ℝ)
    (h₁ : Valid (figS10First p q rho sigma))
    (h₂ : Valid (figS10Second (1-(1-p)*(1-q)) (p/(1-(1-p)*(1-q))) rho' sigma')) :
    let s := figS10First p q rho sigma
    let t := figS10Second (1-(1-p)*(1-q)) (p/(1-(1-p)*(1-q))) rho' sigma'
    (∀ i, marginal i s = marginal i t) ∧
      lagDet s 0 = 0 ∧ 0 < lagDet t 0 := by
  sorry

/-- Emission reduction at positive lags, with a common left-invertible emission matrix. -/
theorem deconvolve_pair_law {L X : Type} [Fintype L] [Fintype X] [DecidableEq L]
    (E : Matrix X L ℝ) (left : Matrix L X ℝ) (h : left * E = 1)
    (J : Matrix L L ℝ) :
    left * (E * J * E.transpose) * left.transpose = J := by
  sorry

end OrderedDisplaysChallenge
