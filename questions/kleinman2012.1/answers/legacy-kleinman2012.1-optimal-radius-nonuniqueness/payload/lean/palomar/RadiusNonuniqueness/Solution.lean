import RadiusNonuniqueness.Main

set_option autoImplicit false
open scoped BigOperators

namespace RadiusNonuniquenessChallenge
open RadiusNonuniqueness

theorem finite_cone_gap
    {P S : Type*} [Fintype P] [DecidableEq S]
    (edges : Finset S) (a : P → ℝ) (b : S → P → ℝ)
    (w : S → ℝ) (d : P → ℝ) (m ε : ℝ)
    (hm : 0 < m) (heps : ε < m / 2)
    (hw : ∀ s ∈ edges, m ≤ w s)
    (herr : ∀ p, |d p - ∑ s ∈ edges, w s * b s p| ≤ ε)
    (hgap : ∀ s ∈ edges, 0 ≤ ∑ p : P, a p * b s p)
    (hnorm : 0 < ∑ p : P, |a p|)
    (hcertificate : (∑ p : P, |a p|) ≤
      2 * ∑ s ∈ edges, ∑ p : P, a p * b s p) :
    0 < ∑ p : P, a p * d p := by
  exact RadiusNonuniqueness.finite_cone_gap edges a b w d m ε hm heps hw herr hgap hnorm hcertificate

theorem certified_has_half_radius (a : Coefficients) (hc : Certified a) :
    HasRadius a (1 / 2) := by
  exact RadiusNonuniqueness.certified_has_half_radius a hc

theorem mixture_exact_half_radius : ExactHalfRadius mixture := by
  exact RadiusNonuniqueness.mixture_exact_half_radius

theorem bme_has_half_radius : HasRadius base (1 / 2) := by
  exact RadiusNonuniqueness.bme_has_half_radius

theorem witness_scores :
    score base witnessT (fun p => (witnessData p : ℝ)) = 141 / 16 ∧
    score mixture witnessU (fun p => (witnessData p : ℝ)) = 437 / 8 := by
  exact RadiusNonuniqueness.witness_scores

theorem symmetric_counterexample :
    (∀ (t : TreeId) (p : Coord),
      (mixture t p : ℚ) / 16 = kleinmanCoefficient (topology t) p) ∧
    FConsistent ∧ PermutationInvariant ∧ ExactHalfRadius mixture ∧
    StrictMetric witnessData ∧ UniqueMinimum base witnessData witnessT ∧
    UniqueMinimum mixture witnessData witnessU ∧ witnessT ≠ witnessU := by
  exact RadiusNonuniqueness.symmetric_counterexample

theorem separating_mixture_unique
    {I A O : Type*} [Fintype I]
    (weights : I → ℝ) (observe : I → A → O)
    (hweights : ∀ i, 0 ≤ weights i)
    (hseparate : ActiveSeparating weights observe)
    (target : A) (cost : I → O → ℝ)
    (hweak : ∀ (i : I) (other : A),
      cost i (observe i target) ≤ cost i (observe i other))
    (hstrict : ∀ (i : I) (other : A), observe i target ≠ observe i other →
      cost i (observe i target) < cost i (observe i other)) :
    ∀ other : A, other ≠ target →
      WeightedScore weights observe cost target <
        WeightedScore weights observe cost other := by
  exact RadiusNonuniqueness.separating_mixture_unique weights observe hweights hseparate target cost hweak hstrict

theorem nonseparating_identical_scores
    {I A O : Type*} [Fintype I]
    (weights : I → ℝ) (observe : I → A → O)
    (hweights : ∀ i, 0 ≤ weights i)
    (hseparate : ¬ActiveSeparating weights observe) :
    ∃ a b : A, a ≠ b ∧
      ∀ cost : I → O → ℝ,
        WeightedScore weights observe cost a = WeightedScore weights observe cost b := by
  exact RadiusNonuniqueness.nonseparating_identical_scores weights observe hweights hseparate

end RadiusNonuniquenessChallenge
