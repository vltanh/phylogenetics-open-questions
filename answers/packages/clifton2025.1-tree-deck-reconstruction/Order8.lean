module
public import Order7
@[expose] public section
namespace TreeReconstruction.Finite
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem exact80 : Exact false 8 7 := by
  constructor
  · exact check_upper (c:=key80) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=6) (A:=s32) (B:=s33)
        (by decide +kernel) (by decide) i (by omega)
theorem exact81 : Exact true 8 5 := by
  constructor
  · exact check_upper (c:=key81) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=4) (A:=s34) (B:=s38)
        (by decide +kernel) (by decide) i (by omega)
end TreeReconstruction.Finite
