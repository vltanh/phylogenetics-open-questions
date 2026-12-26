module
public import SidedSplits.Ballots
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SidedSplits
open Finset
open scoped Classical

def sample : Dissimilarity (Fin 4) :=
  ![![0,11,14,9],![11,0,23,14],![14,23,0,19],![9,14,19,0]]

end SidedSplits
