module

public import Mathlib

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

/-- Offspring counts in a haploid population. -/
def offspring (n : ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  p^i * (1-p)^(n-i) * n.choose i

/-- Parental probability for a carrier of relative fitness w. -/
def share (n : ℕ) (w : ℝ) (k : ℕ) : ℝ :=
  w*k / (n+(w-1)*k)

def offspringLaw (n : ℕ) (w : ℝ) (k : ℕ) : ℕ → ℝ :=
  offspring n (share n w k)

/-- A single founding copy, indexed forward in generations. -/
def generation (n : ℕ) (w : ℝ) : ℕ → ℕ → ℝ
  | 0, i => if i = 1 then 1 else 0
  | t+1, i => ∑ k ∈ Finset.range (n+1), generation n w t k * offspringLaw n w k i

def countMean (n : ℕ) (w : ℝ) (t : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), generation n w t i * f i

def interior (n : ℕ) (w : ℝ) (t : ℕ) : ℝ :=
  1 - generation n w t 0 - generation n w t n

def odds (n i : ℕ) : ℝ :=
  Real.log (i+1:ℝ) - Real.log (n-i+1:ℝ)

/-- Threshold K separates the states with uniform positive drift. -/
def driftGap (w K : ℝ) : ℝ := Real.log ((2*w/(w+1))*(K/(K+1)))

def bonus (w K : ℝ) : ℝ :=
  (driftGap w K + Real.log 2) * Real.exp (2*w*K)

def merit (n : ℕ) (w K : ℝ) (k : ℕ) : ℝ :=
  odds n k + if k = 0 then bonus w K else 0

def window (n : ℕ) (w K : ℝ) : ℕ :=
  ⌈2*(2*Real.log (n+1:ℝ)+bonus w K) / (driftGap w K * (1-1/w))⌉₊

end SweepTracts
