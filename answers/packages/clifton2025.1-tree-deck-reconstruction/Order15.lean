module
public import Order14
public import FiniteSlices
@[expose] public section
namespace TreeReconstruction.Finite
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem block15_0_0 : Slice 15 0 512 false key150 := by decide +kernel
private theorem block15_0_512 : Slice 15 512 512 false key150 := by decide +kernel
private theorem block15_0_1024 : Slice 15 1024 512 false key150 := by decide +kernel
private theorem block15_0_1536 : Slice 15 1536 512 false key150 := by decide +kernel
private theorem block15_0_2048 : Slice 15 2048 512 false key150 := by decide +kernel
private theorem block15_0_2560 : Slice 15 2560 512 false key150 := by decide +kernel
private theorem block15_0_3072 : Slice 15 3072 512 false key150 := by decide +kernel
private theorem block15_0_3584 : Slice 15 3584 512 false key150 := by decide +kernel
private theorem block15_0_4096 : Slice 15 4096 512 false key150 := by decide +kernel
private theorem block15_0_4608 : Slice 15 4608 242 false key150 := by decide +kernel
theorem exact150 : Exact false 15 12 := by
  constructor
  · exact check_slices (c:=key150) (total:=4850) (by decide +kernel) (by decide +kernel) (join_slices (join_slices (join_slices (join_slices block15_0_0 block15_0_512) (join_slices block15_0_1024 block15_0_1536)) (join_slices (join_slices block15_0_2048 block15_0_2560) (join_slices block15_0_3072 block15_0_3584))) (join_slices block15_0_4096 block15_0_4608))
  · exact fun i hi=>check_lower (k:=11) (A:=s8658) (B:=s8681)
        (by decide +kernel) (by decide) i (by omega)
private theorem block15_1_0 : Slice 15 0 512 true key151 := by decide +kernel
private theorem block15_1_512 : Slice 15 512 512 true key151 := by decide +kernel
private theorem block15_1_1024 : Slice 15 1024 512 true key151 := by decide +kernel
private theorem block15_1_1536 : Slice 15 1536 512 true key151 := by decide +kernel
private theorem block15_1_2048 : Slice 15 2048 512 true key151 := by decide +kernel
private theorem block15_1_2560 : Slice 15 2560 512 true key151 := by decide +kernel
private theorem block15_1_3072 : Slice 15 3072 512 true key151 := by decide +kernel
private theorem block15_1_3584 : Slice 15 3584 512 true key151 := by decide +kernel
private theorem block15_1_4096 : Slice 15 4096 512 true key151 := by decide +kernel
private theorem block15_1_4608 : Slice 15 4608 242 true key151 := by decide +kernel
theorem exact151 : Exact true 15 7 := by
  constructor
  · exact check_slices (c:=key151) (total:=4850) (by decide +kernel) (by decide +kernel) (join_slices (join_slices (join_slices (join_slices block15_1_0 block15_1_512) (join_slices block15_1_1024 block15_1_1536)) (join_slices (join_slices block15_1_2048 block15_1_2560) (join_slices block15_1_3072 block15_1_3584))) (join_slices block15_1_4096 block15_1_4608))
  · exact fun i hi=>check_lower (k:=6) (A:=s6140) (B:=s6157)
        (by decide +kernel) (by decide) i (by omega)
end TreeReconstruction.Finite
