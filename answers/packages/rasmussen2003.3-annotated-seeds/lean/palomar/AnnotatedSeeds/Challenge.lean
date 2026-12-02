module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
open scoped BigOperators

namespace AnnotatedSeeds

variable {H R K : Type*}

noncomputable def total [Fintype H] (w : H → ℝ) : ℝ := ∑ h, w h

noncomputable def posterior [Fintype H] (w : H → ℝ) (h : H) : ℝ :=
  w h / total w

noncomputable def eventMass (p : H → ℝ) (C : Finset H) : ℝ := ∑ h ∈ C, p h

noncomputable def tilted [DecidableEq H] (p : H → ℝ) (C : Finset H) (η : ℝ)
    (h : H) : ℝ :=
  (1 - η) * p h + (if h ∈ C then η * p h / eventMass p C else 0)

noncomputable def logTerm (x y : ℝ) : ℝ :=
  if x = 0 then 0 else x * Real.log (x / y)

noncomputable def relativeEntropy [Fintype H] (p q : H → ℝ) : ℝ :=
  ∑ h, logTerm (p h) (q h)

noncomputable def binaryEntropy (a b : ℝ) : ℝ :=
  logTerm a b + logTerm (1 - a) (1 - b)

noncomputable def expectedLogRatio [Fintype H] (Q w u : H → ℝ) : ℝ :=
  ∑ h, Q h * Real.log (u h / w h)

noncomputable def parameterMass [Fintype R] [Fintype K]
    (row : R → K → ℝ) (times : H → R → K → ℕ) (h : H) : ℝ :=
  ∏ r, ∏ k, row r k ^ times h r k

noncomputable def expectedUses [Fintype H]
    (Q : H → ℝ) (times : H → R → K → ℕ) (r : R) (k : K) : ℝ :=
  ∑ h, Q h * (times h r k : ℝ)

noncomputable def smoothRow [Fintype K] (p c : K → ℝ) (κ : ℝ) (k : K) : ℝ :=
  (c k + κ * p k) / (total c + κ)

def isLaw [Fintype H] (Q : H → ℝ) : Prop :=
  (∀ h, 0 ≤ Q h) ∧ total Q = 1

end AnnotatedSeeds
-- END SHARED DEFINITIONS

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
