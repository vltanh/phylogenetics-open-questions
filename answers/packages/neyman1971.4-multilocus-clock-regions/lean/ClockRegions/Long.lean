module
public import ClockRegions.Blocks
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {X : Type} [Fintype X]

def empiricalGood {I : Type} (Y : X → I → ℝ) (p : I → ℝ) (e : ℝ) (x : X) :=
  ∀ i, |Y x i - p i| ≤ e

def limited {I : Type} (L R b e : ℝ) (Y a : I → ℝ) :=
  ∃ r ∈ Set.Icc L R, ∀ i, |Y i - matchProbability b (r * a i)| ≤ 2*e

def clipped (e z : ℝ) := min (1/2) (max (min (1/2) e) z)

end ClockRegions
