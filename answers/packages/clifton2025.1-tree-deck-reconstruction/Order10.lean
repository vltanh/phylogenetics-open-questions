module
public import Order9
@[expose] public section
namespace TreeReconstruction.Finite
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem exact100 : Exact false 10 8 := by
  constructor
  · exact check_upper (c:=key100) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=7) (A:=s107) (B:=s119)
        (by decide +kernel) (by decide) i (by omega)
theorem exact101 : Exact true 10 6 := by
  constructor
  · exact check_upper (c:=key101) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=5) (A:=s135) (B:=s137)
        (by decide +kernel) (by decide) i (by omega)
end TreeReconstruction.Finite
