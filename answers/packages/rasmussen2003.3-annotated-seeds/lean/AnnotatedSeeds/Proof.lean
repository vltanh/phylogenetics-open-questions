module

public import AnnotatedSeeds.Model

@[expose] public section

open scoped BigOperators

namespace AnnotatedSeedsChallenge

open AnnotatedSeeds

variable {H R K : Type*}

theorem variational_identity [Fintype H] [Nonempty H] (w u Q : H → ℝ)
    (hw : ∀ h, 0 < w h) (hu : ∀ h, 0 < u h) (hQ : isLaw Q) :
    Real.log (total u / total w) =
      expectedLogRatio Q w u - relativeEntropy Q (posterior w) +
        relativeEntropy Q (posterior u) := by
  sorry

theorem event_entropy [DecidableEq H] [Fintype H]
    (p : H → ℝ) (hp : isLaw p) (hpos : ∀ h, 0 < p h)
    (C : Finset H) (hm : 0 < eventMass p C) (η : ℝ) (hη : 0 ≤ η ∧ η ≤ 1) :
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

theorem positive_m_step [Fintype K]
    (p c : K → ℝ) (hp : isLaw p) (hpos : ∀ k, 0 < p k)
    (hc : ∀ k, 0 ≤ c k) (κ : ℝ) (hk : 0 < κ) :
    isLaw (smoothRow p c κ) ∧ (∀ k, 0 < smoothRow p c κ k) ∧
      κ * relativeEntropy p (smoothRow p c κ) ≤
        expectedLogRatio c p (smoothRow p c κ) := by
  sorry

end AnnotatedSeedsChallenge
