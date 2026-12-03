import StarDecomposition.Results

open scoped BigOperators Topology
open Filter MeasureTheory ProbabilityTheory

namespace StarDecompositionChallenge

open StarDecomposition

theorem first_refinement_expansion (a : Taxon → ℝ) (S : Split) (curve : ℝ → Law) (d : Law)
    (ha : interiorPendants a) (hS : 2 ≤ S.card) (hSc : 2 ≤ (Sᶜ).card)
    (hzero : curve 0 = starLaw a)
    (hcurve : ∃ η : ℝ, 0 < η ∧ ∀ t, 0 ≤ t → t < η → positiveLaw (curve t))
    (hrem : keepsRemainder curve (starLaw a) d) :
    0 < fisher (starLaw a) (residual a (splitTangent a S)) (residual a (splitTangent a S)) ∧
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t, 0 < t → t < δ →
      |score (splitModel S) (curve t) - score starModel (curve t) -
        t ^ 2 * gain a S d / 2| ≤ C * t ^ 3 := by
  exact @StarDecomposition.first_refinement_expansion

theorem rational_certificate :
    (318 < gain witnessPendant wrongCherry witnessDirection ∧
      gain witnessPendant wrongCherry witnessDirection < 320) ∧
    (179 < sSup otherGains ∧ sSup otherGains < 180) ∧
    (10 < max (gain witnessPendant leftCherry witnessDirection)
            (gain witnessPendant rightCherry witnessDirection) ∧
      max (gain witnessPendant leftCherry witnessDirection)
            (gain witnessPendant rightCherry witnessDirection) < 11) := by
  exact @StarDecomposition.rational_certificate

theorem wrong_first_split :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      interiorPendants witnessPendant ∧
      Real.exp (-t) ∈ Set.Ioo (0 : ℝ) 1 ∧ Real.exp (-5 * t) ∈ Set.Ioo (0 : ℝ) 1 ∧
      positiveLaw (witness t) ∧ ¬containsSplit trueSplits wrongCherry ∧
      firstStep (witness t) wrongCherry ∧
      (∃ ρ : ℝ, 0 < ρ ∧ ∀ q : Law, positiveLaw q →
        (∀ x, |q x - witness t x| < ρ) → firstStep q wrongCherry) := by
  exact @StarDecomposition.wrong_first_split

theorem inconsistent_under_iid :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        [MeasurableSpace Pattern] [MeasurableSingletonClass Pattern]
        (X : ℕ → Ω → Pattern) (output : ℕ → Ω → Finset Split),
        (∀ i, Measurable (X i)) → iIndepFun X μ →
        (∀ i x, (μ {ω | X i ω = x}).toReal = witness t x) →
        (∀ n ω S, firstStep (empirical X n ω) S → containsSplit (output n ω) S) →
        (∀ n, MeasurableSet {ω | sameSplits (output n ω) trueSplits}) →
        (∀ᵐ ω ∂μ, ∀ᶠ n in atTop, firstStep (empirical X n ω) wrongCherry ∧
          ¬sameSplits (output n ω) trueSplits) ∧
        Tendsto (fun n => (μ {ω | sameSplits (output n ω) trueSplits}).toReal)
          atTop (𝓝 (0 : ℝ)) := by
  exact @StarDecomposition.inconsistent_under_iid

end StarDecompositionChallenge
