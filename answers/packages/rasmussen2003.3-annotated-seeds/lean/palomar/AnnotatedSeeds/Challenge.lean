module

public import AnnotatedSeeds.Model

@[expose] public section

open scoped BigOperators

namespace AnnotatedSeedsChallenge

open AnnotatedSeeds

variable {H R K : Type*}

theorem relativeEntropy_nonnegative [Fintype H] (p q : H → ℝ)
    (hp : isLaw p) (hq : isLaw q) (hpos : ∀ h, 0 < q h) :
    0 ≤ relativeEntropy p q := by
  sorry

theorem variational_identity [Fintype H] [Nonempty H] (w u Q : H → ℝ)
    (hw : ∀ h, 0 < w h) (hu : ∀ h, 0 < u h) (hQ : isLaw Q) :
    Real.log (total u / total w) =
      expectedLogRatio Q w u - relativeEntropy Q (posterior w) +
        relativeEntropy Q (posterior u) := by
  sorry

theorem event_entropy [DecidableEq H] [Fintype H]
    (p : H → ℝ) (hp : isLaw p) (_hpos : ∀ h, 0 < p h)
    (C : Finset H) (hm : 0 < eventMass p C) (η : ℝ) (_hη : 0 ≤ η ∧ η ≤ 1) :
    relativeEntropy (tilted p C η) p =
      binaryEntropy (eventMass p C + η * (1 - eventMass p C)) (eventMass p C) := by
  sorry

theorem count_expansion [Fintype H] [Fintype R] [Fintype K]
    (p q : R → K → ℝ) (hp : ∀ r k, 0 < p r k) (hq : ∀ r k, 0 < q r k)
    (Q : H → ℝ) (times : H → R → K → ℕ) :
    expectedLogRatio Q (parameterMass p times) (parameterMass q times) =
      ∑ r, ∑ k, expectedUses Q times r k * Real.log (q r k / p r k) := by
  sorry

theorem certificate [DecidableEq H] [Fintype H] [Nonempty H]
    (w u : H → ℝ) (hw : ∀ h, 0 < w h) (hu : ∀ h, 0 < u h)
    (C : Finset H) (hC : 0 < eventMass (posterior w) C)
    (η : ℝ) (hη : 0 ≤ η ∧ η ≤ 1) :
    expectedLogRatio (tilted (posterior w) C η) w u -
      binaryEntropy (eventMass (posterior w) C + η * (1 - eventMass (posterior w) C))
        (eventMass (posterior w) C) ≤ Real.log (total u / total w) := by
  sorry

theorem dataset_certificate {I : Type*} [Fintype I] (Paths : I → Type*)
    [∀ i, Fintype (Paths i)] [∀ i, Nonempty (Paths i)] [∀ i, DecidableEq (Paths i)]
    (w u : (i : I) → Paths i → ℝ) (C : (i : I) → Finset (Paths i)) (η : I → ℝ)
    (hw : ∀ i h, 0 < w i h) (hu : ∀ i h, 0 < u i h)
    (hC : ∀ i, 0 < eventMass (posterior (w i)) (C i))
    (hη : ∀ i, 0 ≤ η i ∧ η i ≤ 1) :
    (∑ i, let p := posterior (w i)
          let γ := eventMass p (C i)
          expectedLogRatio (tilted p (C i) (η i)) (w i) (u i) -
            binaryEntropy (γ + η i * (1 - γ)) γ) ≤
      ∑ i, Real.log (total (u i) / total (w i)) := by
  sorry

theorem parameter_certificate [DecidableEq H] [Fintype H] [Nonempty H]
    [Fintype R] [Fintype K] (p q : R → K → ℝ)
    (hp : ∀ r k, 0 < p r k) (hq : ∀ r k, 0 < q r k)
    (times : H → R → K → ℕ) (C : Finset H)
    (hC : 0 < eventMass (posterior (parameterMass p times)) C)
    (η : ℝ) (hη : 0 ≤ η ∧ η ≤ 1) :
    let w := parameterMass p times
    let γ := eventMass (posterior w) C
    let Q := tilted (posterior w) C η
    (∑ r, ∑ k, expectedUses Q times r k * Real.log (q r k / p r k)) -
      binaryEntropy (γ + η * (1 - γ)) γ ≤
      Real.log (total (parameterMass q times) / total w) := by
  sorry

theorem positive_m_step [Fintype K]
    (p c : K → ℝ) (hp : isLaw p) (hpos : ∀ k, 0 < p k)
    (hc : ∀ k, 0 ≤ c k) (κ : ℝ) (hk : 0 < κ) :
    isLaw (smoothRow p c κ) ∧ (∀ k, 0 < smoothRow p c κ k) ∧
      κ * relativeEntropy p (smoothRow p c κ) ≤
        expectedLogRatio c p (smoothRow p c κ) := by
  sorry

theorem smoothed_row_optimal [Fintype K] (p c candidate : K → ℝ)
    (hp : isLaw p) (hpos : ∀ k, 0 < p k) (hc : ∀ k, 0 ≤ c k)
    (hcan : isLaw candidate) (hcanPos : ∀ k, 0 < candidate k)
    (κ : ℝ) (hk : 0 < κ) :
    (∑ k, (c k + κ * p k) * Real.log (candidate k)) ≤
      ∑ k, (c k + κ * p k) * Real.log (smoothRow p c κ k) := by
  sorry

end AnnotatedSeedsChallenge
