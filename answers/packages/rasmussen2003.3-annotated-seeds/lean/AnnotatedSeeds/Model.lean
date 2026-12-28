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
