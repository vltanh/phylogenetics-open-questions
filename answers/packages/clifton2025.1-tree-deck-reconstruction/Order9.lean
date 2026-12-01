module
public import Order8
@[expose] public section
namespace TreeReconstruction.Finite
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem exact90 : Exact false 9 8 := by
  constructor
  · exact check_upper (c:=key90) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=7) (A:=s89) (B:=s92)
        (by decide +kernel) (by decide) i (by omega)
theorem exact91 : Exact true 9 6 := by
  constructor
  · exact check_upper (c:=key91) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=5) (A:=s89) (B:=s91)
        (by decide +kernel) (by decide) i (by omega)
end TreeReconstruction.Finite
