module
public import MixtureRisk.Geometry
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

def low (g : ℝ → ℝ) (a b c d e : ℝ) := g (a+b+e)+g (c+d+e)
def mid (g : ℝ → ℝ) (a b c d e : ℝ) := g (a+c+e)+g (b+d+e)
def high (g : ℝ → ℝ) (a b c d e : ℝ) := g (a+d+e)+g (b+c+e)

def risk (g : ℝ → ℝ) (a b c d e : ℝ) :=
  ((if low g a b c d e < mid g a b c d 0 then (1:ℝ) else 0) +
   (if low g a b c d e < high g a b c d 0 then (1:ℝ) else 0))/3

end MixtureRisk
