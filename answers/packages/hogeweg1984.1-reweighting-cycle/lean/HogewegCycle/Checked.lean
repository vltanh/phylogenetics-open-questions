module
public import HogewegCycle.Progressive
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HogewegCycle
open Finset
open scoped Classical

set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

theorem allOptimal : (guides 4).all accepted = true := by
  decide +kernel

end HogewegCycle
