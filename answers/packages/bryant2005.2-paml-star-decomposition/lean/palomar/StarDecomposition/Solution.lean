import StarDecomposition.Results

open scoped BigOperators Topology
open Filter MeasureTheory ProbabilityTheory StarDecomposition

namespace StarDecompositionChallenge

theorem kernel_path (f g : ℝ) (a c : State) :
    (∑ b : State, kernel f a b * kernel g b c) = kernel (f * g) a c := by
  exact StarDecomposition.kernel_path f g a c

theorem false_split_and_positive_lengths (t : ℝ) (ht : 0 < t) :
    interiorPendants witnessPendant ∧
    Real.exp (-t) ∈ Set.Ioo (0 : ℝ) 1 ∧ Real.exp (-5 * t) ∈ Set.Ioo (0 : ℝ) 1 ∧
    ¬containsSplit trueSplits wrongCherry := by
  exact StarDecomposition.false_split_and_positive_lengths t ht

theorem witness_positiveLaw (t : ℝ) (ht : 0 < t) : positiveLaw (witness t) := by
  exact StarDecomposition.witness_positiveLaw t ht

theorem eventual_firstStep_of_profile (curve : ℝ → Law) (S : Split) (g : Split → ℝ)
    (hS : S.card = 2) (hpos : 0 < g S)
    (hstrict : ∀ T, T.card = 2 → T ≠ S → g T < g S)
    (hprofile : ∀ T, T.card = 2 →
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t, 0 < t → t < δ →
        |score (splitModel T) (curve t) - score starModel (curve t) -
          t ^ 2 * g T / 2| ≤ C * t ^ 3) :
    ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, firstStep (curve t) S := by
  exact StarDecomposition.eventual_firstStep_of_profile curve S g hS hpos hstrict hprofile

theorem empirical_tendsto_of_iid {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Pattern) (p : Law)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hprob : ∀ i x, (μ {ω | X i ω = x}).toReal = p x) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => empirical X n ω) atTop (𝓝 p) := by
  exact StarDecomposition.empirical_tendsto_of_iid μ X p hX hindep hprob

theorem inconsistency_of_open_wrong_split {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Pattern) (p : Law) (output : ℕ → Ω → Finset Split)
    (hp : positiveLaw p) (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hprob : ∀ i x, (μ {ω | X i ω = x}).toReal = p x)
    (hlocal : ∃ ρ : ℝ, 0 < ρ ∧ ∀ q : Law, positiveLaw q →
      (∀ x, |q x - p x| < ρ) → firstStep q wrongCherry)
    (hkeep : ∀ n ω S, firstStep (empirical X n ω) S → containsSplit (output n ω) S)
    (hset : ∀ n, MeasurableSet {ω | sameSplits (output n ω) trueSplits}) :
    (∀ᵐ ω ∂μ, ∀ᶠ n in atTop, firstStep (empirical X n ω) wrongCherry ∧
      ¬sameSplits (output n ω) trueSplits) ∧
    Tendsto (fun n => (μ {ω | sameSplits (output n ω) trueSplits}).toReal)
      atTop (𝓝 (0 : ℝ)) := by
  exact StarDecomposition.inconsistency_of_open_wrong_split μ X p output hp hX hindep hprob hlocal hkeep hset

end StarDecompositionChallenge
