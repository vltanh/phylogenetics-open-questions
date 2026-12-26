module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real
open scoped Classical

def entropy (t : ℝ) := ((1+t)*log (1+t)+(1-t)*log (1-t))/2

def series (t : ℝ) := t^2+t^4/6+t^6/15

def gap (t : ℝ) := 57/40*series t-t^2

def excess (x : ℝ) := x+x^2*(101/100+x^5/2)-1

def cost (n k : ℝ) := k-1-k*(k-1)/(4*(n-1))

def target (n k : ℝ) :=
  (1+1/(4*(n-1)))*(k*log k/log 2) - k*(k-1)/(2*(n-1)) - (k-1)

def base (n a b : ℝ) := (a*(a-1)+b*(b-1))/(4*(n-1))

def mixed (n a b : ℝ) := a*b/(2*(n-1))

def margin (n : ℝ) := 1/(64*n)

end CompleteMDC
