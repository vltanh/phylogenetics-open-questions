module

public import QuartetCalibration.Defs

@[expose] public section
noncomputable section
namespace QuartetCalibration

open Finset

def evenSide (n k : ℕ) : ℝ :=
  if Even (n-k) then n.choose k else 0

def oddSide (n k : ℕ) : ℝ :=
  if Even (n-k) then 0 else n.choose k

def sideValue (n : ℕ) (w : ℕ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ k ∈ range (n+1), w k * f k

def logCurve (h : ℝ) (x : ℝ) := -Real.log (1-h*x)

end QuartetCalibration
