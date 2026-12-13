module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace EPARateScalerFocus

/-- Global address of a counter in a site-major, rate-minor array. -/
def correctIndex (rates start localSite rate : ℕ) : ℕ :=
  (start + localSite) * rates + rate

/-- Address used when the focus shift is measured in sites instead of counters. -/
def observedIndex (rates start localSite rate : ℕ) : ℕ :=
  start + localSite * rates + rate

/-- Signed displacement of the starting pointer of a focused partition. -/
def scalerShift (rates : ℕ) (perRate : Bool) (offset : ℤ) : ℤ :=
  offset * (if perRate then (rates : ℤ) else 1)

noncomputable section

/-- Recovered weighted exact site likelihood when the per-rate counters have errors. -/
def recoveredSite {Rate : Type*} [Fintype Rate]
    (scale : ℝ) (contribution : Rate → ℝ) (counterError : Rate → ℤ) : ℝ :=
  ∑ r, contribution r * scale ^ (-counterError r)

end
end EPARateScalerFocus
