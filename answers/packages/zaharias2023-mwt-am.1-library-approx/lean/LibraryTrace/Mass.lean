module
public import LibraryTrace.Definitions
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LibraryTrace
open Finset Filter
open scoped Classical

def mass {k : ℕ} {width : Layout k} (w : Weights width) : ℕ :=
  ∑ i, ∑ j, if i < j then ∑ x, ∑ y, w i j x y else 0

def scaled {k : ℕ} {width : Layout k} (w : Weights width) (R : ℕ) : Weights width :=
  fun i j x y => R * w i j x y / mass w

def supportSize {k : ℕ} {width : Layout k} (w : Weights width) : ℕ :=
  mass (fun i j x y => if 0 < w i j x y then 1 else 0)

end LibraryTrace
