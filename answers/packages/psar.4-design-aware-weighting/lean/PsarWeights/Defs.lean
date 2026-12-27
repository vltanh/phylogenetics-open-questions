import Mathlib

open scoped BigOperators

namespace PsarWeights
noncomputable section

/-- Inclusion mass of one alignment in a finite sample design. -/
def inclusion {Ω T : Type*} [Fintype T]
    (r : T → ℝ) (seen : T → Ω → Bool) (x : Ω) : ℝ :=
  ∑ t, if seen t x then r t else 0

/-- Score of the set of distinct observed alignments, with fixed state weights. -/
def linearScore {Ω T : Type*} [Fintype Ω]
    (seen : T → Ω → Bool) (w h : Ω → ℝ) (t : T) : ℝ :=
  ∑ x, if seen t x then w x * h x else 0

def expectedScore {Ω T : Type*} [Fintype Ω] [Fintype T]
    (r : T → ℝ) (seen : T → Ω → Bool) (w h : Ω → ℝ) : ℝ :=
  ∑ t, r t * linearScore seen w h t

/-- Product mass of finitely many independent, not necessarily identical draws. -/
def drawMass {D Ω : Type*} [Fintype D]
    (q : D → Ω → ℝ) (s : D → Ω) : ℝ := ∏ d, q d (s d)

/-- Whether a draw vector contains an alignment. -/
def hit {D Ω : Type*} [Fintype D] [DecidableEq Ω]
    (s : D → Ω) (x : Ω) : Bool := decide (∃ d, s d = x)

/-- Expected value of a support-only estimator after a nonzero number of Bernoulli draws.
The n=0 value is merely an algebraic extension. -/
def supportExpectation (n : ℕ) (p a b c : ℝ) : ℝ :=
  a * (1-p)^n + b * p^n + c * (1 - (1-p)^n - p^n)

def supportMean (n : ℕ) (p : ℝ) : ℝ := (1 + p^n - (1-p)^n) / 2

/-- Expected value of a support-only estimator after three Bernoulli draws.
The values a,b,c correspond to observed supports {0},{1},{0,1}. -/
def threeSupportExpectation (p a b c : ℝ) : ℝ :=
  a * (1 - p)^3 + b * p^3 + c * (1 - (1 - p)^3 - p^3)

/-- The distinct-support mean for two Bernoulli draws. -/
def twoSupportMean (p : ℝ) : ℝ := p^2 + (1 / 2) * (1 - (1-p)^2 - p^2)

/-- An endpoint-pair mixture: all contexts other than the two endpoints preserve the pair. -/
def pooledPair (a b r s : ℝ) : ℝ := 1 - a - b + a*r + b*s

def endpointPair (a b r s : ℝ) : ℝ := (a*r + b*s) / (a+b)

/-- A probability-weighted sample from its own law targets this two-state ratio. -/
def squaredPair (p : ℝ) : ℝ := p^2 / (p^2 + (1-p)^2)

end
end PsarWeights
