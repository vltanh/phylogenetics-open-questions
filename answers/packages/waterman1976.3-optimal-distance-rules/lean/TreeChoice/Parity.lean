module
public import TreeChoice.Quartet
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeChoice
open Finset
open scoped Classical

set_option maxHeartbeats 2000000 in
theorem parity (a b c d t : ℝ) (i : Fin 3) :
    votes (odds 0) a b c d t i = votes (evens 0) a b c d t i + parityGap a b c d t := by
  fin_cases i <;> norm_num [votes,model,odds,evens,cherry,parityGap] <;> ring

end TreeChoice
