module
public import HogewegCycle.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HogewegCycle
open Finset
open scoped Classical

set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

theorem strict_two_cycle :
    strictPath [] (singles 8) aPath = true ∧
    strictPath aPath (singles 8) bPath = true ∧
    strictPath bPath (singles 8) aPath = true := by
  decide +kernel

theorem blocks : possible 5 [] (singles 8) = false := by
  decide +kernel

end HogewegCycle
