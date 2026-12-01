import ConcordanceAlpha.Main

namespace ConcordanceAlphaChallenge

open ConcordanceAlpha MeasureTheory Set

theorem evidence_small_bounds {ι : Type*} [Fintype ι] {M : Model ι} {d : ℕ}
    (hv : Valid M) (hm : MinimumExponent M d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      c * a ^ d ≤ Evidence M a ∧ Evidence M a ≤ C * a ^ d := by
  exact ConcordanceAlpha.evidence_small_bounds hv hm

theorem evidence_large_bounds {ι : Type*} [Fintype ι] {M : Model ι} {d : ℕ}
    (hv : Valid M) (hm : MinimumExponent M d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a : ℝ, 1 ≤ a →
      c ≤ Evidence M a ∧ Evidence M a ≤ C := by
  exact ConcordanceAlpha.evidence_large_bounds hv hm

theorem posterior_integrable_iff {ι : Type*} [Fintype ι] {M : Model ι} {d : ℕ}
    (hv : Valid M) (hm : MinimumExponent M d) (h : ℝ → ℝ)
    (hh : Measurable h) (hn : ∀ a : ℝ, 0 < a → 0 ≤ h a) :
    IntegrableOn (fun a => h a * Evidence M a) (Ioi 0) ↔
      IntegrableOn (fun a => h a * a ^ d) (Ioc 0 1) ∧ IntegrableOn h (Ioi 1) := by
  exact ConcordanceAlpha.posterior_integrable_iff hv hm h hh hn

theorem normalizer_positive_iff {ι : Type*} [Fintype ι] {M : Model ι} {d : ℕ}
    (hv : Valid M) (hm : MinimumExponent M d) (h : ℝ → ℝ)
    (hn : ∀ a : ℝ, 0 < a → 0 ≤ h a)
    (hi : IntegrableOn (fun a => h a * Evidence M a) (Ioi 0)) :
    (0 < ∫ a in Ioi (0 : ℝ), h a * Evidence M a) ↔
      0 < volume (Function.support h ∩ Ioi (0 : ℝ)) := by
  exact ConcordanceAlpha.normalizer_positive_iff hv hm h hn hi

theorem common_support_exponent_zero (m t : ℕ) (p : Fin (t + 1) → ℝ)
    (L : Fin (m + 1) → Fin (t + 1) → ℝ)
    (hp : ∀ j, 0 < p j) (hL : ∀ i j, 0 ≤ L i j)
    (hsupport : ∃ j, ∀ i, 0 < L i j) :
    MinimumExponent (topologyModel m t p L) 0 := by
  exact ConcordanceAlpha.common_support_exponent_zero m t p L hp hL hsupport

theorem data_posterior_integrable_iff (m t d : ℕ) (p : Fin (t + 1) → ℝ)
    (L : Fin (m + 1) → Fin (t + 1) → ℝ)
    (hp : ∀ j, 0 < p j) (hL : ∀ i j, 0 ≤ L i j)
    (hm : MinimumExponent (topologyModel m t p L) d)
    (h : ℝ → ℝ) (hh : Measurable h) (hn : ∀ a : ℝ, 0 < a → 0 ≤ h a) :
    IntegrableOn (fun a => h a * DataEvidence m t p L a) (Ioi 0) ↔
      IntegrableOn (fun a => h a * a ^ d) (Ioc 0 1) ∧ IntegrableOn h (Ioi 1) := by
  exact ConcordanceAlpha.data_posterior_integrable_iff m t d p L hp hL hm h hh hn

theorem common_support_propriety (m t : ℕ) (p : Fin (t + 1) → ℝ)
    (L : Fin (m + 1) → Fin (t + 1) → ℝ)
    (hp : ∀ j, 0 < p j) (hL : ∀ i j, 0 ≤ L i j)
    (hsupport : ∃ j, ∀ i, 0 < L i j)
    (h : ℝ → ℝ) (hh : Measurable h) (hn : ∀ a : ℝ, 0 < a → 0 ≤ h a) :
    IntegrableOn (fun a => h a * DataEvidence m t p L a) (Ioi 0) ↔
      IntegrableOn h (Ioi 0) := by
  exact ConcordanceAlpha.common_support_propriety m t p L hp hL hsupport h hh hn

theorem normalized_pairwise_concordance (a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    ((1 + a * b) / (1 + a) - b) / (1 - b) = 1 / (1 + a) := by
  exact ConcordanceAlpha.normalized_pairwise_concordance a b ha hb

theorem table_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (j : ι → ℕ) (a : ℝ) :
    (∏ i, (a * p i + j i)) =
      ∑ S : Finset ι, a ^ S.card * (∏ i ∈ S, p i) * (∏ i ∈ Sᶜ, (j i : ℝ)) := by
  exact ConcordanceAlpha.table_expansion p j a

theorem bernoulli_factor (a p : ℝ) (j : ℕ) (z : ℝ) (ha : 0 < a) (hp : 0 < p) :
    ((j : ℝ) + a * p * z) / (a * p + j) =
      (1 - a * p / (a * p + j)) + (a * p / (a * p + j)) * z := by
  exact ConcordanceAlpha.bernoulli_factor a p j z ha hp

theorem concordance_prior_mixture (a : ℝ) (ha : 0 < a) :
    (∫ v : ℝ in Ioi 0, v * Real.exp (-((1 + a) * v))) = (1 / (1 + a)) ^ 2 := by
  exact ConcordanceAlpha.concordance_prior_mixture a ha

theorem concentration_conditional (c a v u : ℝ) (k m : ℕ) :
    augmentedKernel c a v u k m =
      (c * v * (1 - u) ^ m * Real.exp (-v - Real.log u)) *
        gammaKernel a k (v - Real.log u) := by
  exact ConcordanceAlpha.concentration_conditional c a v u k m

theorem rate_conditional (c a v u : ℝ) (k m : ℕ) :
    augmentedKernel c a v u k m =
      (c * a ^ k * (1 - u) ^ m * Real.exp ((a - 1) * Real.log u)) *
        gammaKernel v 1 (1 + a) := by
  exact ConcordanceAlpha.rate_conditional c a v u k m

theorem beta_conditional (c a v u : ℝ) (k m : ℕ) :
    augmentedKernel c a v u k m =
      (c * a ^ k * v * Real.exp (-v * (1 + a))) * betaKernel u a m := by
  exact ConcordanceAlpha.beta_conditional c a v u k m

theorem conditional_rates_positive (a v u : ℝ) (ha : 0 < a) (hv : 0 < v)
    (hu : 0 < u) (hu1 : u < 1) : 0 < v - Real.log u ∧ 0 < 1 + a := by
  exact ConcordanceAlpha.conditional_rates_positive a v u ha hv hu hu1

end ConcordanceAlphaChallenge
