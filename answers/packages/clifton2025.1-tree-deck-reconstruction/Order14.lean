module
public import Order13
@[expose] public section
namespace TreeReconstruction.Finite
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem exact140 : Exact false 14 11 := by
  constructor
  · exact check_upper (c:=key140) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=10) (A:=s2337) (B:=s2338)
        (by decide +kernel) (by decide) i (by omega)
theorem exact141 : Exact true 14 7 := by
  constructor
  · exact check_upper (c:=key141) (by decide +kernel)
  · exact fun i hi=>check_lower (k:=6) (A:=s3961) (B:=s3978)
        (by decide +kernel) (by decide) i (by omega)
end TreeReconstruction.Finite
