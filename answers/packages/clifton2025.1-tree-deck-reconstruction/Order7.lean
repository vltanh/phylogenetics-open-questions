module
public import Order6
@[expose] public section
namespace TreeReconstruction.Finite
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem exact70 : Exact false 7 6 := by
  constructor
  · exact check_upper (c:=key70) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=5) (A:=s16) (B:=s17)
        (by decide +kernel) (by decide) i (by omega)
theorem exact71 : Exact true 7 4 := by
  constructor
  · exact check_upper (c:=key71) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=3) (A:=s14) (B:=s15)
        (by decide +kernel) (by decide) i (by omega)
end TreeReconstruction.Finite
