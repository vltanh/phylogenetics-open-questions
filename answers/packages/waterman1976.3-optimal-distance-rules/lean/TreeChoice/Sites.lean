module
public import TreeChoice.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeChoice
open Finset
open scoped Classical

def bitCost (a b : Bool) : ℕ := if a = b then 0 else 1

def binary {n : ℕ} (x y : Fin n → Bool) :=
  ∑ i : Fin n, 2^i.val * bitCost (x i) (y i)

end TreeChoice
