module
public import Mathlib
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace PivotPaths
open scoped BigOperators

def row {I : Type*} [Fintype I] (a x : I → ℝ) := ∑ i,a i*x i
def step (s d τ : ℝ) := τ/(s+d*τ)
def rate (N D s d : ℝ) := (s*D-N*d)/s^2
def reduced (N D s d : ℝ) := D-N*d/s
def blocking (v slope t : ℝ) := slope<0 ∧ v+slope*t=0

end PivotPaths
-- END SHARED DEFINITIONS
