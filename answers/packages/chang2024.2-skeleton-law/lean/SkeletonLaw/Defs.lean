module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public noncomputable section
namespace SkeletonLaw
open Finset Real Filter Topology
open scoped Classical

def defect (n κ : ℕ) := n - 1 - κ

def series (w : ℕ → ℝ) (m : ℕ) (v : ℝ) :=
  ∑ d ∈ range (m+1), w d * v^d

def refs (n : ℕ) (a : ℕ → ℝ) := (n.factorial : ℝ) * a (n-1)

def mass {I : Type*} (u : Finset I) (p f : I → ℝ) := ∑ i ∈ u, p i * f i

def penalty (v a b : ℝ) := a - v * b

def ratio (s : ℕ → ℝ) (k : ℕ) := s (k+1) / s k

def eventWeight {I : Type*} (v : ℝ) (active : I → ℕ) (rate : I → ℝ) (i : I) :=
  v^(active i) * rate i

def mg (a b v : ℝ) := exp (-penalty v a b)

def hit {I : Type*} [DecidableEq I] (s : Finset I) (i : I) : ℝ := if i ∈ s then 1 else 0

def localRatio (t : ℕ) (f e : ℝ) :=
  let u : ℝ := t
  (u*(u-1) + 1/2 + 1/(2*(2*u-3)) + (f+e)*(u-1) + f*e) / ((u+f)*(2*u-1))

end SkeletonLaw
