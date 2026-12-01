module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public noncomputable section
namespace HigherYule
open MeasureTheory Set Filter
open scoped BigOperators Interval

/-- Ranks are ordered highest first. Every clock operates per taxon of its own rank. -/
def Positive (rates : List ℝ) := rates ≠ [] ∧ ∀ b ∈ rates, 0 < b

def highest (rates : List ℝ) : ℝ := rates.foldr max 0

/-- Every birth at the new last rank creates a new taxon; births already counted
at higher ranks also create one at this rank. This is the integrated mean drift. -/
def extend (b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t + b * Real.exp (b*t) * ∫ u in (0:ℝ)..t, Real.exp (-b*u)*f u

def mean (rs : List ℝ) : ℝ → ℝ := rs.foldl (fun f b => extend b f) (fun _ => 1)
def growth (rs : List ℝ) (t : ℝ) := deriv (mean rs) t / mean rs t
def window (rs : List ℝ) (h t : ℝ) := mean rs (t+h) / mean rs t

def laplace (f : ℝ → ℝ) (z : ℝ) := ∫ u in Ici (0:ℝ), Real.exp (-z*u)*f u
def denominator (rs : List ℝ) (z : ℝ) := (rs.map (fun b => z-b)).prod

def pairsum : List ℝ → ℝ
  | [] => 0
  | b :: rs => b * rs.sum + pairsum rs

def multiplicity (rs : List ℝ) : ℕ := rs.count (highest rs)
def lead (rs : List ℝ) : ℝ :=
  (highest rs)^(rs.length-1) /
    ((Nat.factorial (multiplicity rs-1) : ℝ) *
      ((rs.filter (fun b => b < highest rs)).map (fun b => highest rs-b)).prod)

def homogeneous : List ℝ → ℕ → ℝ
  | [], n => if n = 0 then 1 else 0
  | b :: rs, n => ∑ j ∈ Finset.range (n+1), b^j * homogeneous rs (n-j)

def approx (rs : List ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), homogeneous rs j * t^j / Nat.factorial j

def errorBound (rs : List ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  (rs.sum*t)^(k+1) / Nat.factorial (k+1) / (1 - rs.sum*t/(k+2:ℕ))

end HigherYule
