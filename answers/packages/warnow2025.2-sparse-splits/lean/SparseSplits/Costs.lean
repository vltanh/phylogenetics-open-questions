module
public import SparseSplits.Model
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

def cellLoss {n : ℕ} (x : Call n) (s : Split n) : ℕ :=
  (univ.filter fun i => x i ≠ none ∧ x i ≠ some (s i)).card

def minLoss {n : ℕ} (N : Candidate n) (x : Call n) : ℕ :=
  sInf {k | ∃ s, N.2.displays s ∧ cellLoss x s = k}

end SparseSplits
