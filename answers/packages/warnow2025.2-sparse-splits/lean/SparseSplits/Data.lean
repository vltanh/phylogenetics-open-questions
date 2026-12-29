module
public import SparseSplits.Separator
public import SparseSplits.Model
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

def label {n : ℕ} (S : Finset ℕ) : Split n := fun x => decide (x.val ∈ S)

def data {n m : ℕ} (F : Fin m → Finset ℕ) : Alignment n m :=
  fun j i => some (label (F j) i)

def shows {n : ℕ} (N : Candidate n) (S : Finset ℕ) : Prop :=
  N.2.displays (label S)

end SparseSplits
