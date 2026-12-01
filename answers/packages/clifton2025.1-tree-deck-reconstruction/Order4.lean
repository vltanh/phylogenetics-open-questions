module
public import FiniteData
@[expose] public section
namespace TreeReconstruction.Finite
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem exact40 : Exact false 4 4 := by
  constructor
  · exact check_upper (c:=key40) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=3) (A:=s3) (B:=s4)
        (by decide +kernel) (by decide) i (by omega)
theorem exact41 : Exact true 4 4 := by
  constructor
  · exact check_upper (c:=key41) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=3) (A:=s3) (B:=s4)
        (by decide +kernel) (by decide) i (by omega)
end TreeReconstruction.Finite
