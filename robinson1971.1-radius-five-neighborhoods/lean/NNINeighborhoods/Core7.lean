import NNINeighborhoods.Core7Data
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace NNINeighborhoods

theorem universe7_insertion : trees7.toList = insertionTrees 7 := by decide

theorem universe7_count : trees7.size = 945 := by decide

theorem universe7_nodup : trees7.toList.Nodup := by decide

theorem core5_rows_exact : RowsExact 7 trees7 coreData5 := by decide

theorem core5_certificate : RowConditions coreData5 := by decide

theorem core5_full_change : fullChangeSix trees7 coreData5 =
    [0, 0, 0, 0, 168, 320] := by decide

theorem core5_shape_multiplicity : shapeMultiplicity 7 5 trees7 =
    630 := by decide

theorem core5_source_shape :
    coreShape 7 (trees7.getD coreData5.source []) = 5 := by decide

theorem core6_rows_exact : RowsExact 7 trees7 coreData6 := by decide

theorem core6_certificate : RowConditions coreData6 := by decide

theorem core6_full_change : fullChangeSix trees7 coreData6 =
    [0, 0, 0, 0, 112, 304] := by decide

theorem core6_shape_multiplicity : shapeMultiplicity 7 6 trees7 =
    315 := by decide

theorem core6_source_shape :
    coreShape 7 (trees7.getD coreData6.source []) = 6 := by decide

end NNINeighborhoods
