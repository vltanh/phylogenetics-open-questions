module
public import Order12
@[expose] public section
namespace TreeReconstruction.Finite
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem exact130 : Exact false 13 10 := by
  constructor
  · exact check_upper (c:=key130) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=9) (A:=s1047) (B:=s1053)
        (by decide +kernel) (by decide) i (by omega)
theorem exact131 : Exact true 13 6 := by
  constructor
  · exact check_upper (c:=key131) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=5) (A:=s891) (B:=s893)
        (by decide +kernel) (by decide) i (by omega)
end TreeReconstruction.Finite
