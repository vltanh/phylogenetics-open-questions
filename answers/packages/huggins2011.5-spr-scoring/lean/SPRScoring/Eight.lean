module
public import SPRScoring.Cherry
@[expose] public noncomputable section
namespace SPRScoring
open scoped Classical
open Finset SimpleGraph

theorem improved8 :
    loss8 home8 = 107 ∧ loss8 aim8 = 103 ∧
    aim8.1 ∈ alternatives home8.1 ∧ aim8.2 ∈ alternatives home8.2 ∧
    loss8 (aim8.1,home8.2) = 112 ∧ loss8 (home8.1,aim8.2) = 108 := by
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem strict8 : (regrafts home8).all (fun t => decide (108 ≤ loss8 t)) = true := by
  decide +kernel

end SPRScoring
