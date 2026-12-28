module
public import Order4
@[expose] public section
namespace TreeReconstruction.Finite
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem exact50 : Exact false 5 5 := by
  constructor
  · exact check_upper (c:=key50) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=4) (A:=s6) (B:=s7)
        (by decide +kernel) (by decide) i (by omega)
theorem exact51 : Exact true 5 4 := by
  constructor
  · exact check_upper (c:=key51) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=3) (A:=s5) (B:=s6)
        (by decide +kernel) (by decide) i (by omega)
end TreeReconstruction.Finite
