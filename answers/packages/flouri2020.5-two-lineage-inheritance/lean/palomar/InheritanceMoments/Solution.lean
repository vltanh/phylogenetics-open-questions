import InheritanceMoments.Main

noncomputable section

open MeasureTheory ProbabilityTheory InheritanceMoments
open scoped BigOperators

namespace InheritanceMomentsChallenge

theorem counts_iff_moments (μ ν : Law) (n : ℕ) :
    SameCounts μ ν n ↔ SameMoments μ ν n := by
  exact InheritanceMoments.counts_iff_moments μ ν n

theorem countMass_nonneg (μ : Law) (n k : ℕ) : 0 ≤ countMass μ n k := by
  exact InheritanceMoments.countMass_nonneg μ n k

theorem countMass_total (μ : Law) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), countMass μ n k = 1 := by
  exact InheritanceMoments.countMass_total μ n

theorem routingAverage_eq {S : Type*} [Fintype S] (μ : Law)
    (left right : S → ℕ) (coefficient : S → ℝ) :
    routingAverage μ left right coefficient =
      ∑ s, coefficient s * mixedMoment μ (left s) (right s) := by
  exact InheritanceMoments.routingAverage_eq μ left right coefficient

theorem routingAverage_eq_of_sameMoments {S : Type*} [Fintype S] {μ ν : Law} {n : ℕ}
    (h : SameMoments μ ν n) (left right : S → ℕ) (coefficient : S → ℝ)
    (hcap : ∀ s, left s + right s ≤ n) :
    routingAverage μ left right coefficient = routingAverage ν left right coefficient := by
  exact InheritanceMoments.routingAverage_eq_of_sameMoments h left right coefficient hcap

theorem genealogyAverage_eq {G : Type*} [MeasurableSpace G] (μ : Law)
    (ρ : Measure G) [SFinite ρ] (left right : G → ℕ) (coefficient : G → ℝ)
    (hi : Integrable (Function.uncurry (genealogyDensity left right coefficient))
      ((μ : Measure unitInterval).prod ρ)) :
    genealogyAverage μ ρ left right coefficient =
      ∫ g, coefficient g * mixedMoment μ (left g) (right g) ∂ρ := by
  exact InheritanceMoments.genealogyAverage_eq μ ρ left right coefficient hi

theorem genealogyAverage_eq_of_sameMoments {G : Type*} [MeasurableSpace G]
    {μ ν : Law} {n : ℕ} (h : SameMoments μ ν n) (ρ : Measure G) [SFinite ρ]
    (left right : G → ℕ) (coefficient : G → ℝ)
    (hcap : ∀ g, left g + right g ≤ n)
    (hμ : Integrable (Function.uncurry (genealogyDensity left right coefficient))
      ((μ : Measure unitInterval).prod ρ))
    (hν : Integrable (Function.uncurry (genealogyDensity left right coefficient))
      ((ν : Measure unitInterval).prod ρ)) :
    genealogyAverage μ ρ left right coefficient =
      genealogyAverage ν ρ left right coefficient := by
  exact InheritanceMoments.genealogyAverage_eq_of_sameMoments h ρ left right coefficient hcap hμ hν

theorem historyWeight_total (c p : ℝ) : ∑ h, historyWeight c p h = 1 := by
  exact InheritanceMoments.historyWeight_total c p

theorem historyWeight_nonneg {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : PulseHistory) : 0 ≤ historyWeight c p h := by
  exact InheritanceMoments.historyWeight_nonneg hc0 hc1 hp0 hp1 h

theorem pulseLikelihood_nonneg {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : PulseHistory → ℝ) (hK : ∀ h, 0 ≤ K h) :
    0 ≤ pulseLikelihood c K p := by
  exact InheritanceMoments.pulseLikelihood_nonneg hc0 hc1 hp0 hp1 K hK

theorem pulseLikelihood_total {O : Type*} [Fintype O] (c p : ℝ)
    (K : PulseHistory → O → ℝ) (hK : ∀ h, ∑ o, K h o = 1) :
    ∑ o, pulseLikelihood c (fun h => K h o) p = 1 := by
  exact InheritanceMoments.pulseLikelihood_total c p K hK

theorem pulseAverage_eq_of_moments {μ ν : Law}
    (hm : moment μ 1 = moment ν 1) (hs : moment μ 2 = moment ν 2)
    (c : ℝ) (K : PulseHistory → ℝ) : pulseAverage μ c K = pulseAverage ν c K := by
  exact InheritanceMoments.pulseAverage_eq_of_moments hm hs c K

theorem oneAverage_eq (μ : Law) (K : Bool → ℝ) :
    oneAverage μ K = oneLikelihood K (moment μ 1) := by
  exact InheritanceMoments.oneAverage_eq μ K

theorem multilocus_equivalence {L : Type*} [Fintype L] {μ ν : Law}
    (hm : moment μ 1 = moment ν 1) (hs : moment μ 2 = moment ν 2)
    (c : L → ℝ) (K : L → PulseHistory → ℝ) :
    ∏ l, pulseAverage μ (c l) (K l) = ∏ l, pulseAverage ν (c l) (K l) := by
  exact InheritanceMoments.multilocus_equivalence hm hs c K

theorem mean_le_one (μ : Law) : moment μ 1 ≤ 1 := by
  exact InheritanceMoments.mean_le_one μ

theorem second_le_mean (μ : Law) : moment μ 2 ≤ moment μ 1 := by
  exact InheritanceMoments.second_le_mean μ

theorem mean_sq_le_second (μ : Law) : moment μ 1 ^ 2 ≤ moment μ 2 := by
  exact InheritanceMoments.mean_sq_le_second μ

theorem two_atom_representation (μ : Law) :
    ∃ x w : unitInterval, SameMoments μ (twoPointLaw x w) 2 := by
  exact InheritanceMoments.two_atom_representation μ

theorem two_call_reduction (μ : Law) :
    0 ≤ supportPoint μ ∧ supportPoint μ ≤ 1 ∧
    0 ≤ supportWeight μ ∧ supportWeight μ ≤ 1 ∧
    ∀ c K, pulseAverage μ c K =
      (1 - supportWeight μ) * pulseLikelihood c K 0 +
      supportWeight μ * pulseLikelihood c K (supportPoint μ) := by
  exact InheritanceMoments.two_call_reduction μ

theorem zero_variance_single_call (μ : Law) (hv : variance μ = 0)
    (c : ℝ) (K : PulseHistory → ℝ) :
    pulseAverage μ c K = pulseLikelihood c K (moment μ 1) := by
  exact InheritanceMoments.zero_variance_single_call μ hv c K

theorem interior_bounds {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hv : m ^ 2 < s) (hs : s < m) :
    0 < interiorLower m s ∧ interiorLower m s < m ∧
    m < interiorUpper m s ∧ interiorUpper m s < 1 ∧
    0 < interiorWeight m s ∧ interiorWeight m s < 1 := by
  exact InheritanceMoments.interior_bounds hm0 hm1 hv hs

theorem interior_moments {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hv : m ^ 2 < s) (hs : s < m) :
    interiorWeight m s * interiorUpper m s +
      (1 - interiorWeight m s) * interiorLower m s = m ∧
    interiorWeight m s * interiorUpper m s ^ 2 +
      (1 - interiorWeight m s) * interiorLower m s ^ 2 = s := by
  exact InheritanceMoments.interior_moments hm0 hm1 hv hs

theorem interior_two_call_reduction (μ : Law)
    (hm0 : 0 < moment μ 1) (hm1 : moment μ 1 < 1)
    (hv : moment μ 1 ^ 2 < moment μ 2) (hs : moment μ 2 < moment μ 1) :
    ∃ x y w : unitInterval,
      (0 < (x : ℝ) ∧ (x : ℝ) < (y : ℝ) ∧ (y : ℝ) < 1 ∧
       0 < (w : ℝ) ∧ (w : ℝ) < 1) ∧
      SameMoments μ (twoNodeLaw x y w) 2 ∧
      ∀ c K, pulseAverage μ c K =
        (1 - (w : ℝ)) * pulseLikelihood c K x + (w : ℝ) * pulseLikelihood c K y := by
  exact InheritanceMoments.interior_two_call_reduction μ hm0 hm1 hv hs

theorem withinProbability_from_history (c a b p : ℝ) :
    pulseLikelihood c (withinEmission a b) p = withinProbability c a b p := by
  exact InheritanceMoments.withinProbability_from_history c a b p

theorem crossProbability_from_route (a p : ℝ) :
    oneLikelihood (fun h => if h then a else 0) p = crossProbability a p := by
  exact InheritanceMoments.crossProbability_from_route a p

theorem crossAverage_eq (μ : Law) (a : ℝ) : crossAverage μ a = a * moment μ 1 := by
  exact InheritanceMoments.crossAverage_eq μ a

theorem withinAverage_eq (μ : Law) (c a b : ℝ) :
    withinAverage μ c a b =
      c + (1 - c) * (a * moment μ 2 + b * (1 - 2 * moment μ 1 + moment μ 2)) := by
  exact InheritanceMoments.withinAverage_eq μ c a b

theorem observables_iff_moments (μ ν : Law) {c a b : ℝ}
    (hc : c < 1) (ha : 0 < a) (hb : 0 ≤ b) :
    (crossAverage μ a = crossAverage ν a ∧ withinAverage μ c a b = withinAverage ν c a b) ↔
      (moment μ 1 = moment ν 1 ∧ moment μ 2 = moment ν 2) := by
  exact InheritanceMoments.observables_iff_moments μ ν hc ha hb

theorem recover_moments (μ : Law) {c a b : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 1) (hab : a + b ≠ 0) :
    moment μ 1 = crossAverage μ a / a ∧
    moment μ 2 = ((withinAverage μ c a b - c) / (1 - c) - b +
      2 * b * (crossAverage μ a / a)) / (a + b) := by
  exact InheritanceMoments.recover_moments μ ha hc hab

theorem variance_effect (μ : Law) (c a b : ℝ) :
    withinAverage μ c a b - withinProbability c a b (moment μ 1) =
      (1 - c) * (a + b) * variance μ := by
  exact InheritanceMoments.variance_effect μ c a b

theorem variance_detectable (μ : Law) {c a b : ℝ} (hc : c < 1) (hab : 0 < a + b) :
    withinAverage μ c a b = withinProbability c a b (moment μ 1) ↔ variance μ = 0 := by
  exact InheritanceMoments.variance_detectable μ hc hab

theorem examples_sameMoments : SameMoments exampleLawA exampleLawB 2 := by
  exact InheritanceMoments.examples_sameMoments

theorem examples_distinct : exampleLawA ≠ exampleLawB := by
  exact InheritanceMoments.examples_distinct

theorem example_atoms_interior :
    (0 < (quarter : ℝ) ∧ (quarter : ℝ) < 1) ∧
    (0 < (threeQuarters : ℝ) ∧ (threeQuarters : ℝ) < 1) ∧
    (0 < (eighth : ℝ) ∧ (eighth : ℝ) < 1) ∧
    (0 < (twoThirds : ℝ) ∧ (twoThirds : ℝ) < 1) ∧
    (0 < (half : ℝ) ∧ (half : ℝ) < 1) ∧
    (0 < (nineThirteenths : ℝ) ∧ (nineThirteenths : ℝ) < 1) := by
  exact InheritanceMoments.example_atoms_interior

theorem distinct_indistinguishable_laws : exampleLawA ≠ exampleLawB ∧
    ∀ c K, pulseAverage exampleLawA c K = pulseAverage exampleLawB c K := by
  exact InheritanceMoments.distinct_indistinguishable_laws

end InheritanceMomentsChallenge
