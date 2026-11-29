module
public import Order5
@[expose] public section
namespace TreeReconstruction.Finite
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem exact60 : Exact false 6 5 := by
  constructor
  · exact check_upper (c:=key60) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=4) (A:=s9) (B:=s10)
        (by decide +kernel) (by decide) i (by omega)
theorem exact61 : Exact true 6 4 := by
  constructor
  · exact check_upper (c:=key61) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=3) (A:=s8) (B:=s9)
        (by decide +kernel) (by decide) i (by omega)
end TreeReconstruction.Finite
