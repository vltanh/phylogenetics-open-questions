module

public import TripletPareto.PackData

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def mixes4 : List Comparison := [
    (206176256000, [(206158430211,2), (50332161,1)]),
    (68770856960, [(206158430211,1), (50332161,2)]),
    (68739399680, [(206158430211,1), (33554947,4), (2097187,1)]),
    (206158430480, [(206158430211,2), (33555201,1)]),
    (137438954256, [(206158430211,1), (33555201,2)]),
    (137438953776, [(206158430211,1), (33554947,4), (2097187,1)]),
    (50331696, [(50332161,2), (2097187,1)]),
    (3146496, [(33555201,2), (2097187,1)]),
    (3145762, [(2097187,1)]),
    (2097202, [(2097187,1)])]

theorem proof4 : allChecked 15 mixes4 = true := by decide +kernel

end
end TripletPareto
