module
public import Order10
@[expose] public section
namespace TreeReconstruction.Finite
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem exact110 : Exact false 11 10 := by
  constructor
  · exact check_upper (c:=key110) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=9) (A:=s389) (B:=s395)
        (by decide +kernel) (by decide) i (by omega)
theorem exact111 : Exact true 11 6 := by
  constructor
  · exact check_upper (c:=key111) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=5) (A:=s233) (B:=s235)
        (by decide +kernel) (by decide) i (by omega)
end TreeReconstruction.Finite
