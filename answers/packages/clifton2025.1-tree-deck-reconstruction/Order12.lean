module
public import Order11
@[expose] public section
namespace TreeReconstruction.Finite
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem exact120 : Exact false 12 10 := by
  constructor
  · exact check_upper (c:=key120) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=9) (A:=s596) (B:=s602)
        (by decide +kernel) (by decide) i (by omega)
theorem exact121 : Exact true 12 6 := by
  constructor
  · exact check_upper (c:=key121) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=5) (A:=s440) (B:=s442)
        (by decide +kernel) (by decide) i (by omega)
end TreeReconstruction.Finite
