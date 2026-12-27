module

public import ReccsSpectralProfile.Main

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators

open ReccsSpectralProfile

namespace ReccsSpectralProfileChallenge

/-- Proposition 2, the exact torus graphs share the required input data. -/
theorem torus_profiles (m : Nat) (hm : 7 ≤ m) (hOdd : Odd m) :
    profileMatches (slowTorus m) (fasterTorus m) Prod.snd ∧
    blockDegreesMatch (slowTorus m) (fasterTorus m) Prod.snd ∧
    matchingAcrossBlocks (slowTorus m) (fasterTorus m) ∧
    simple (slowTorus m) ∧ simple (fasterTorus m) ∧
    connected (slowTorus m) ∧ connected (fasterTorus m) ∧
    triangleFree (slowTorus m) ∧ triangleFree (fasterTorus m) ∧
    ¬ bipartite (slowTorus m) ∧ ¬ bipartite (fasterTorus m) ∧
    (∀ v, degree (slowTorus m) v = 5 ∧ degree (fasterTorus m) v = 5) ∧
    ∀ b, cutMinimum (slowTorus m) (blockVertices Prod.snd b) 4 :=
  ReccsSpectralProfile.torus_profiles m hm hOdd

/-- Proposition 2, the normalized gap of each graph is a cycle gap divided by five. -/
theorem torus_gaps (m : Nat) (hm : 7 ≤ m) (hOdd : Odd m) :
    gap (slowTorus m) = cycleGap (m * m) / 5 ∧
    gap (fasterTorus m) = cycleGap (5 * m) / 5 :=
  ReccsSpectralProfile.torus_gaps m hm hOdd

/-- Proposition 2, the ratio is asymptotic to m squared divided by 25. -/
theorem torus_time_ratio :
    Tendsto (fun k : Nat =>
      let m := 2 * k + 7
      characteristicTime (gap (slowTorus m)) / characteristicTime (gap (fasterTorus m)) /
        ((m : ℝ) ^ 2 / 25)) atTop (nhds 1) :=
  ReccsSpectralProfile.torus_time_ratio

/-- Theorem 3, sharp-scale pairs on an unbounded sequence of sizes.
The construction uses a bipartite Ramanujan graph. -/
theorem sharp_profile_separation :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ cutoff : Nat,
      ∃ n : Nat, cutoff < n ∧
      ∃ slow fast : Adjacency (Fin n × Bool),
        simple slow ∧ simple fast ∧ connected slow ∧ connected fast ∧
        ¬ bipartite slow ∧ ¬ bipartite fast ∧ triangleFree slow ∧ triangleFree fast ∧
        (∀ v, degree slow v = 9 ∧ degree fast v = 9) ∧
        profileMatches slow fast Prod.snd ∧ blockDegreesMatch slow fast Prod.snd ∧
        matchingAcrossBlocks slow fast ∧
        (∀ b, cutMinimum slow (blockVertices Prod.snd b) 8) ∧
        0 < gap slow ∧ gap slow < 1 ∧ 0 < gap fast ∧ gap fast < 1 ∧
        lo * ((2 * n : Nat) : ℝ) ^ 2 ≤ characteristicTime (gap slow) / characteristicTime (gap fast) ∧
        characteristicTime (gap slow) / characteristicTime (gap fast) ≤ hi * ((2 * n : Nat) : ℝ) ^ 2 :=
  ReccsSpectralProfile.sharp_profile_separation

/-- Theorem 3, the upper and lower absolute time bounds at a fixed regular degree. -/
theorem fixed_degree_time_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (graph : Adjacency V) (d : Nat) (hRegular : ∀ v, degree graph v = d)
    (hDegree : 2 ≤ d) (hSize : 2 * (1 + d ^ 2) < Fintype.card V)
    (hSimple : simple graph) (hConnected : connected graph) :
    0 < gap graph ∧ gap graph < 1 ∧
    1 / Real.log (d : ℝ) ≤ characteristicTime (gap graph) ∧
    characteristicTime (gap graph) ≤ (d : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 2 / 2 :=
  ReccsSpectralProfile.fixed_degree_time_bounds graph d hRegular hDegree hSize hSimple hConnected

/-- Proposition 4, additive error when both inputs induce the same predictor law. -/
theorem common_law_absolute_error {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (predict : Ω → ℝ)
    (low high : ℝ) (hOrder : low < high)
    (hLow : Integrable (fun ω => |predict ω - low|) P)
    (hHigh : Integrable (fun ω => |predict ω - high|) P) :
    (high - low) / 2 ≤
      max (∫ ω, |predict ω - low| ∂P) (∫ ω, |predict ω - high| ∂P) :=
  ReccsSpectralProfile.common_law_absolute_error P predict low high hOrder hLow hHigh

/-- Proposition 4, disjoint success intervals for a common predictor law. -/
theorem common_law_multiplicative_error {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (predict : Ω → ℝ)
    (hMeasurable : Measurable predict) (low high factor : ℝ)
    (hLow : 0 < low) (hOrder : low < high) (hFactor : 1 ≤ factor)
    (hSeparated : factor ^ 2 < high / low) :
    min (P.real (predict ⁻¹' Set.Icc (low / factor) (factor * low)))
        (P.real (predict ⁻¹' Set.Icc (high / factor) (factor * high))) ≤ 1 / 2 :=
  ReccsSpectralProfile.common_law_multiplicative_error P predict hMeasurable low high factor hLow hOrder hFactor hSeparated

/-- Proposition 5, evaluating each minimum at the other minimizer. -/
theorem rayleigh_sandwich {Vector : Type*} (formG formH : Vector → ℝ)
    (centered : Set Vector) {modeG modeH : Vector}
    (hModeG : modeG ∈ centered) (hModeH : modeH ∈ centered)
    (hMinG : ∀ f ∈ centered, formG modeG ≤ formG f)
    (hMinH : ∀ f ∈ centered, formH modeH ≤ formH f) :
    formH modeH - formG modeH ≤ formH modeH - formG modeG ∧
      formH modeH - formG modeG ≤ formH modeG - formG modeG :=
  ReccsSpectralProfile.rayleigh_sandwich formG formH centered hModeG hModeH hMinG hMinH

/-- Proposition 5, stability from relative form comparisons. -/
theorem relative_form_stability {Vector : Type*} (formG formH : Vector → ℝ)
    (centered : Set Vector) {modeG modeH : Vector} (epsilon : ℝ)
    (hEps : 0 ≤ epsilon ∧ epsilon < 1)
    (hModeG : modeG ∈ centered) (hModeH : modeH ∈ centered)
    (hMinG : ∀ f ∈ centered, formG modeG ≤ formG f)
    (hMinH : ∀ f ∈ centered, formH modeH ≤ formH f)
    (hRelative : ∀ f ∈ centered,
      (1 - epsilon) * formG f ≤ formH f ∧ formH f ≤ (1 + epsilon) * formG f) :
    (1 - epsilon) * formG modeG ≤ formH modeH ∧
      formH modeH ≤ (1 + epsilon) * formG modeG :=
  ReccsSpectralProfile.relative_form_stability formG formH centered epsilon hEps hModeG hModeH hMinG hMinH hRelative

theorem midpoint_attains {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (low high : ℝ) (h : low < high) :
    max (∫ _ : Ω, |(low + high) / 2 - low| ∂P)
        (∫ _ : Ω, |(low + high) / 2 - high| ∂P) = (high - low) / 2 :=
  ReccsSpectralProfile.midpoint_attains P low high h

theorem common_prediction_iff (low high factor : ℝ)
    (hLow : 0 < low) (hOrder : low < high) (hFactor : 1 ≤ factor) :
    (∃ z, z ∈ Set.Icc (low / factor) (factor * low) ∧
      z ∈ Set.Icc (high / factor) (factor * high)) ↔ high / low ≤ factor ^ 2 :=
  ReccsSpectralProfile.common_prediction_iff low high factor hLow hOrder hFactor

theorem packing_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (predict : Ω → ℝ) (meas : Measurable predict)
    {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (c : ℝ)
    (sep : ∀ i j, i < j → c * t i < t j / c) :
    ∃ i, P.real (predict ⁻¹' Set.Icc (t i / c) (c * t i)) ≤ 1 / (n : ℝ) :=
  ReccsSpectralProfile.packing_bound P predict meas hn t c sep

end ReccsSpectralProfileChallenge
