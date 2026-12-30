module

public import NonbinaryQDC.Main

/-! Source proofs of the independent targets. This file never imports the Challenge. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace NonbinaryQDCChallenge
open NonbinaryQDC

theorem star_probability : ProbabilityVector starLaw := by
  exact NonbinaryQDC.star_probability

theorem resolved_probability (r : Quartet) {g : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    ProbabilityVector (resolvedLaw r g) := by
  exact NonbinaryQDC.resolved_probability r hg hg1

theorem star_no_call {h : Frequencies} {ε : ℝ} (hε : 0 ≤ ε)
    (hc : Close h starLaw ε) : calls h ε = ∅ := by
  exact NonbinaryQDC.star_no_call hε hc

theorem resolved_calls_sound {h : Frequencies} {r : Quartet} {g ε : ℝ}
    (hg : 0 ≤ g) (hε : 0 ≤ ε) (hc : Close h (resolvedLaw r g) ε) :
    calls h ε ⊆ {r} := by
  exact NonbinaryQDC.resolved_calls_sound hg hε hc

theorem resolved_exact_calls {h : Frequencies} {r : Quartet} {g ε : ℝ}
    (hε : 0 ≤ ε) (hgap : 3 * ε < g) (hc : Close h (resolvedLaw r g) ε) :
    calls h ε = {r} := by
  exact NonbinaryQDC.resolved_exact_calls hε hgap hc

theorem model_calls_sound {truth : Option Quartet} {h : Frequencies} {g ε : ℝ}
    (hg : 0 ≤ g) (hε : 0 ≤ ε) (hc : Close h (population truth g) ε) :
    calls h ε ⊆ truthCalls truth := by
  exact NonbinaryQDC.model_calls_sound hg hε hc

theorem exact_calls {truth : Option Quartet} {h : Frequencies} {g ε : ℝ}
    (hε : 0 ≤ ε) (hc : Close h (population truth g) ε)
    (hgap : ∀ r, truth = some r → 3 * ε < g) :
    calls h ε = truthCalls truth := by
  exact NonbinaryQDC.exact_calls hε hc hgap

theorem family_calls_sound {Q : Type*} (truth : Q → Option Quartet)
    (gap ε : Q → ℝ) (h : Q → Frequencies) (hgap : ∀ q, 0 ≤ gap q)
    (hε : ∀ q, 0 ≤ ε q) (hc : ∀ q, Close (h q) (population (truth q) (gap q)) (ε q)) :
    ∀ q, callTable ε h q ⊆ truthTable truth q := by
  exact NonbinaryQDC.family_calls_sound truth gap ε h hgap hε hc

theorem family_exact_calls {Q : Type*} (truth : Q → Option Quartet)
    (gap ε : Q → ℝ) (h : Q → Frequencies) (hε : ∀ q, 0 ≤ ε q)
    (hc : ∀ q, Close (h q) (population (truth q) (gap q)) (ε q))
    (hgap : ∀ q r, truth q = some r → 3 * ε q < gap q) :
    callTable ε h = truthTable truth := by
  exact NonbinaryQDC.family_exact_calls truth gap ε h hε hc hgap

theorem family_decoder_exact {Q Output : Type*} (truth : Q → Option Quartet)
    (gap ε : Q → ℝ) (h : Q → Frequencies)
    (decode : (Q → Finset Quartet) → Output) (hε : ∀ q, 0 ≤ ε q)
    (hc : ∀ q, Close (h q) (population (truth q) (gap q)) (ε q))
    (hgap : ∀ q r, truth q = some r → 3 * ε q < gap q) :
    decode (callTable ε h) = decode (truthTable truth) := by
  exact NonbinaryQDC.family_decoder_exact truth gap ε h decode hε hc hgap

theorem midpoint_probability (r : Quartet) {g : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    ProbabilityVector (midpoint r g) := by
  exact NonbinaryQDC.midpoint_probability r hg hg1

theorem midpoint_indistinguishable (r : Quartet) {g : ℝ} (hg : 0 ≤ g) :
    Close (midpoint r g) starLaw (g / 3) ∧
      Close (midpoint r g) (resolvedLaw r g) (g / 3) := by
  exact NonbinaryQDC.midpoint_indistinguishable r hg

theorem midpoint_coordinate_distances (r : Quartet) {g : ℝ} (hg : 0 ≤ g) :
    |midpoint r g r - starLaw r| = g / 3 ∧
      |midpoint r g r - resolvedLaw r g r| = g / 3 := by
  exact NonbinaryQDC.midpoint_coordinate_distances r hg

theorem no_robust_classifier (r : Quartet) {g ε : ℝ}
    (hg : 0 < g) (hg1 : g ≤ 1) (hε : g / 3 ≤ ε) :
    ¬ ∃ decide : Frequencies → Option Quartet,
      RobustAt decide starLaw ε none ∧ RobustAt decide (resolvedLaw r g) ε (some r) := by
  exact NonbinaryQDC.no_robust_classifier r hg hg1 hε

theorem eventMass_union_bound {Ω I : Type*} [Fintype Ω] [Fintype I]
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (bad : I → Ω → Prop) :
    eventMass weight (fun ω => ∃ i, bad i ω) ≤ ∑ i, eventMass weight (bad i) := by
  exact NonbinaryQDC.eventMass_union_bound weight hw bad

theorem weighted_decoder_failure_bound {Ω Q Output : Type*} [Fintype Ω] [Fintype Q]
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (truth : Q → Option Quartet) (gap ε : Q → ℝ)
    (observed : Ω → Q → Frequencies) (decode : (Q → Finset Quartet) → Output)
    (tail : Q → Quartet → ℝ) (hε : ∀ q, 0 ≤ ε q)
    (hgap : ∀ q r, truth q = some r → 3 * ε q < gap q)
    (htail : ∀ q i, eventMass weight
      (fun ω => ε q < |observed ω q i - population (truth q) (gap q) i|) ≤ tail q i) :
    eventMass weight (fun ω => decode (callTable ε (observed ω)) ≠
      decode (truthTable truth)) ≤ ∑ q, ∑ i, tail q i := by
  exact NonbinaryQDC.weighted_decoder_failure_bound weight hw truth gap ε observed decode tail hε hgap htail

theorem weighted_table_failure_bound {Ω Q : Type*} [Fintype Ω] [Fintype Q]
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (truth : Q → Option Quartet) (gap ε : Q → ℝ) (observed : Ω → Q → Frequencies)
    (tail : Q → Quartet → ℝ) (hε : ∀ q, 0 ≤ ε q)
    (hgap : ∀ q r, truth q = some r → 3 * ε q < gap q)
    (htail : ∀ q i, eventMass weight
      (fun ω => ε q < |observed ω q i - population (truth q) (gap q) i|) ≤ tail q i) :
    eventMass weight (fun ω => callTable ε (observed ω) ≠ truthTable truth) ≤
      ∑ q, ∑ i, tail q i := by
  exact NonbinaryQDC.weighted_table_failure_bound weight hw truth gap ε observed tail hε hgap htail

theorem eventual_family_recovery {Q Output : Type*} [Fintype Q]
    (truth : Q → Option Quartet) (gap : Q → ℝ)
    (ε : ℕ → Q → ℝ) (observed : ℕ → Q → Frequencies)
    (decode : (Q → Finset Quartet) → Output) (hε : ∀ m q, 0 ≤ ε m q)
    (hc : ∀ q, ∃ N : ℕ, ∀ m, N ≤ m →
      Close (observed m q) (population (truth q) (gap q)) (ε m q))
    (hgap : ∀ q r, truth q = some r → ∃ N : ℕ, ∀ m, N ≤ m → 3 * ε m q < gap q) :
    ∃ N : ℕ, ∀ m, N ≤ m →
      callTable (ε m) (observed m) = truthTable truth ∧
      decode (callTable (ε m) (observed m)) = decode (truthTable truth) := by
  exact NonbinaryQDC.eventual_family_recovery truth gap ε observed decode hε hc hgap

open MeasureTheory ProbabilityTheory

theorem directional_calls {truth : Option Quartet} {h : Frequencies} {g ε : ℝ}
    (hε : 0 ≤ ε) (hgap : ∀ r, truth = some r → 3 * ε < g)
    (hd : ∀ i, deviation truth i (h i) (population truth g i) ≤ ε) :
    calls h ε = truthCalls truth := by
  exact NonbinaryQDC.directional_calls hε hgap hd

theorem one_sided_average {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) (X : Fin m → Ω → ℝ)
    (hmX : ∀ j, AEMeasurable (X j) μ) (hb : ∀ j, ∀ᵐ ω ∂μ, X j ω ∈ Set.Icc (0 : ℝ) 1)
    (hi : iIndepFun X μ) (truth : Option Quartet) (i : Quartet)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε < deviation truth i (average X ω) (expectedAverage μ X)} ≤
      Real.exp (-2 * m * ε ^ 2) := by
  exact NonbinaryQDC.one_sided_average μ hm X hmX hb hi truth i hε

theorem directional_sound {truth : Option Quartet} {h : Frequencies} {g ε : ℝ}
    (hg : 0 ≤ g) (hd : ∀ i, deviation truth i (h i) (population truth g i) ≤ ε) :
    calls h ε ⊆ truthCalls truth := by
  exact NonbinaryQDC.directional_sound hg hd

theorem simultaneous_sampling {Ω Q : Type*} [MeasurableSpace Ω] [Fintype Q]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : Q → ℕ) (hm : ∀ q, 0 < m q)
    (X : ∀ q, Quartet → Fin (m q) → Ω → ℝ)
    (hmX : ∀ q i j, AEMeasurable (X q i j) μ)
    (hb : ∀ q i j, ∀ᵐ ω ∂μ, X q i j ω ∈ Set.Icc (0 : ℝ) 1)
    (hi : ∀ q i, iIndepFun (X q i) μ)
    (truth : Q → Option Quartet) (gap ε bias : Q → ℝ)
    (hε : ∀ q, 0 ≤ ε q)
    (hmean : ∀ q i, deviation (truth q) i (expectedAverage μ (X q i))
      (population (truth q) (gap q) i) ≤ bias q) :
    μ.real {ω | ∃ q i, ε q + bias q <
        deviation (truth q) i (average (X q i) ω) (population (truth q) (gap q) i)} ≤
      ∑ q, 3 * Real.exp (-2 * m q * ε q ^ 2) := by
  exact NonbinaryQDC.simultaneous_sampling μ m hm X hmX hb hi truth gap ε bias hε hmean

theorem sampling_bound {Ω Q Output : Type*} [MeasurableSpace Ω] [Fintype Q]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : Q → ℕ) (hm : ∀ q, 0 < m q)
    (X : ∀ q, Quartet → Fin (m q) → Ω → ℝ)
    (hmX : ∀ q i j, AEMeasurable (X q i j) μ)
    (hb : ∀ q i j, ∀ᵐ ω ∂μ, X q i j ω ∈ Set.Icc (0 : ℝ) 1)
    (hi : ∀ q i, iIndepFun (X q i) μ)
    (truth : Q → Option Quartet) (gap ε bias : Q → ℝ)
    (hε : ∀ q, 0 ≤ ε q) (hbias : ∀ q, 0 ≤ bias q)
    (hmean : ∀ q i, deviation (truth q) i (expectedAverage μ (X q i))
      (population (truth q) (gap q) i) ≤ bias q)
    (hgap : ∀ q r, truth q = some r → 3 * (ε q + bias q) < gap q)
    (decode : (Q → Finset Quartet) → Output) :
    μ.real {ω | decode (callTable (fun q => ε q + bias q)
      (fun q i => average (X q i) ω)) ≠ decode (truthTable truth)} ≤
       ∑ q, 3 * Real.exp (-2 * m q * ε q ^ 2) := by
  exact NonbinaryQDC.sampling_bound μ m hm X hmX hb hi truth gap ε bias hε hbias hmean hgap decode

end NonbinaryQDCChallenge
end
