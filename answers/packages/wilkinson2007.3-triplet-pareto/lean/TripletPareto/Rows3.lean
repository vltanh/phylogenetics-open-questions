module

public import TripletPareto.PackData

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def mixes3 : List Comparison := [
    (1048576, [(1,1)]),
    (16, [(1,1)])]

theorem proof3 : allChecked 7 mixes3 = true := by decide +kernel

end
end TripletPareto
