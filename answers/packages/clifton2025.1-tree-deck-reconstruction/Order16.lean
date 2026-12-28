module
public import Order15
public import FiniteSlices
@[expose] public section
namespace TreeReconstruction.Finite
open Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem block16_0_0 : Slice 16 0 512 false key160 := by decide +kernel
private theorem block16_0_512 : Slice 16 512 512 false key160 := by decide +kernel
private theorem block16_0_1024 : Slice 16 1024 512 false key160 := by decide +kernel
private theorem block16_0_1536 : Slice 16 1536 512 false key160 := by decide +kernel
private theorem block16_0_2048 : Slice 16 2048 512 false key160 := by decide +kernel
private theorem block16_0_2560 : Slice 16 2560 512 false key160 := by decide +kernel
private theorem block16_0_3072 : Slice 16 3072 512 false key160 := by decide +kernel
private theorem block16_0_3584 : Slice 16 3584 512 false key160 := by decide +kernel
private theorem block16_0_4096 : Slice 16 4096 512 false key160 := by decide +kernel
private theorem block16_0_4608 : Slice 16 4608 512 false key160 := by decide +kernel
private theorem block16_0_5120 : Slice 16 5120 512 false key160 := by decide +kernel
private theorem block16_0_5632 : Slice 16 5632 512 false key160 := by decide +kernel
private theorem block16_0_6144 : Slice 16 6144 512 false key160 := by decide +kernel
private theorem block16_0_6656 : Slice 16 6656 512 false key160 := by decide +kernel
private theorem block16_0_7168 : Slice 16 7168 512 false key160 := by decide +kernel
private theorem block16_0_7680 : Slice 16 7680 512 false key160 := by decide +kernel
private theorem block16_0_8192 : Slice 16 8192 512 false key160 := by decide +kernel
private theorem block16_0_8704 : Slice 16 8704 512 false key160 := by decide +kernel
private theorem block16_0_9216 : Slice 16 9216 512 false key160 := by decide +kernel
private theorem block16_0_9728 : Slice 16 9728 512 false key160 := by decide +kernel
private theorem block16_0_10240 : Slice 16 10240 512 false key160 := by decide +kernel
private theorem block16_0_10752 : Slice 16 10752 153 false key160 := by decide +kernel
theorem exact160 : Exact false 16 12 := by
  constructor
  · exact check_slices (c:=key160) (total:=10905) (by decide +kernel) (by decide +kernel) (join_slices (join_slices (join_slices (join_slices (join_slices block16_0_0 block16_0_512) (join_slices block16_0_1024 block16_0_1536)) (join_slices (join_slices block16_0_2048 block16_0_2560) (join_slices block16_0_3072 block16_0_3584))) (join_slices (join_slices (join_slices block16_0_4096 block16_0_4608) (join_slices block16_0_5120 block16_0_5632)) (join_slices (join_slices block16_0_6144 block16_0_6656) (join_slices block16_0_7168 block16_0_7680)))) (join_slices (join_slices (join_slices block16_0_8192 block16_0_8704) (join_slices block16_0_9216 block16_0_9728)) (join_slices block16_0_10240 block16_0_10752)))
  · exact fun i hi=>check_lower (k:=11) (A:=s9956) (B:=s11152)
        (by decide +kernel) (by decide) i (by omega)
private theorem block16_1_0 : Slice 16 0 512 true key161 := by decide +kernel
private theorem block16_1_512 : Slice 16 512 512 true key161 := by decide +kernel
private theorem block16_1_1024 : Slice 16 1024 512 true key161 := by decide +kernel
private theorem block16_1_1536 : Slice 16 1536 512 true key161 := by decide +kernel
private theorem block16_1_2048 : Slice 16 2048 512 true key161 := by decide +kernel
private theorem block16_1_2560 : Slice 16 2560 512 true key161 := by decide +kernel
private theorem block16_1_3072 : Slice 16 3072 512 true key161 := by decide +kernel
private theorem block16_1_3584 : Slice 16 3584 512 true key161 := by decide +kernel
private theorem block16_1_4096 : Slice 16 4096 512 true key161 := by decide +kernel
private theorem block16_1_4608 : Slice 16 4608 512 true key161 := by decide +kernel
private theorem block16_1_5120 : Slice 16 5120 512 true key161 := by decide +kernel
private theorem block16_1_5632 : Slice 16 5632 512 true key161 := by decide +kernel
private theorem block16_1_6144 : Slice 16 6144 512 true key161 := by decide +kernel
private theorem block16_1_6656 : Slice 16 6656 512 true key161 := by decide +kernel
private theorem block16_1_7168 : Slice 16 7168 512 true key161 := by decide +kernel
private theorem block16_1_7680 : Slice 16 7680 512 true key161 := by decide +kernel
private theorem block16_1_8192 : Slice 16 8192 512 true key161 := by decide +kernel
private theorem block16_1_8704 : Slice 16 8704 512 true key161 := by decide +kernel
private theorem block16_1_9216 : Slice 16 9216 512 true key161 := by decide +kernel
private theorem block16_1_9728 : Slice 16 9728 512 true key161 := by decide +kernel
private theorem block16_1_10240 : Slice 16 10240 512 true key161 := by decide +kernel
private theorem block16_1_10752 : Slice 16 10752 153 true key161 := by decide +kernel
theorem exact161 : Exact true 16 9 := by
  constructor
  · exact check_slices (c:=key161) (total:=10905) (by decide +kernel) (by decide +kernel) (join_slices (join_slices (join_slices (join_slices (join_slices block16_1_0 block16_1_512) (join_slices block16_1_1024 block16_1_1536)) (join_slices (join_slices block16_1_2048 block16_1_2560) (join_slices block16_1_3072 block16_1_3584))) (join_slices (join_slices (join_slices block16_1_4096 block16_1_4608) (join_slices block16_1_5120 block16_1_5632)) (join_slices (join_slices block16_1_6144 block16_1_6656) (join_slices block16_1_7168 block16_1_7680)))) (join_slices (join_slices (join_slices block16_1_8192 block16_1_8704) (join_slices block16_1_9216 block16_1_9728)) (join_slices block16_1_10240 block16_1_10752)))
  · exact fun i hi=>check_lower (k:=8) (A:=s19743) (B:=s19764)
        (by decide +kernel) (by decide) i (by omega)
end TreeReconstruction.Finite
