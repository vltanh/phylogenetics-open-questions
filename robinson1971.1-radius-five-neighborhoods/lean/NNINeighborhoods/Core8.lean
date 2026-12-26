import NNINeighborhoods.Core8Data
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace NNINeighborhoods

theorem universe8_insertion : trees8.toList = insertionTrees 8 := by decide

theorem universe8_count : trees8.size = 10395 := by decide

theorem universe8_nodup : trees8.toList.Nodup := by decide

theorem core7_rows_exact : RowsExact 8 trees8 coreData7 := by decide

theorem core7_certificate : RowConditions coreData7 := by decide

theorem core7_full_change : fullChangeSix trees8 coreData7 =
    [0, 0, 0, 0, 0, 796] := by decide

theorem core7_shape_multiplicity : shapeMultiplicity 8 7 trees8 =
    5040 := by decide

theorem core7_source_shape :
    coreShape 8 (trees8.getD coreData7.source []) = 7 := by decide

theorem core8_rows_exact : RowsExact 8 trees8 coreData8 := by decide

theorem core8_certificate : RowConditions coreData8 := by decide

theorem core8_full_change : fullChangeSix trees8 coreData8 =
    [0, 0, 0, 0, 0, 528] := by decide

theorem core8_shape_multiplicity : shapeMultiplicity 8 8 trees8 =
    2520 := by decide

theorem core8_source_shape :
    coreShape 8 (trees8.getD coreData8.source []) = 8 := by decide

theorem core9_rows_exact : RowsExact 8 trees8 coreData9 := by decide

theorem core9_certificate : RowConditions coreData9 := by decide

theorem core9_full_change : fullChangeSix trees8 coreData9 =
    [0, 0, 0, 0, 0, 528] := by decide

theorem core9_shape_multiplicity : shapeMultiplicity 8 9 trees8 =
    2520 := by decide

theorem core9_source_shape :
    coreShape 8 (trees8.getD coreData9.source []) = 9 := by decide

theorem core10_rows_exact : RowsExact 8 trees8 coreData10 := by decide

theorem core10_certificate : RowConditions coreData10 := by decide

theorem core10_full_change : fullChangeSix trees8 coreData10 =
    [0, 0, 0, 0, 0, 384] := by decide

theorem core10_shape_multiplicity : shapeMultiplicity 8 10 trees8 =
    315 := by decide

theorem core10_source_shape :
    coreShape 8 (trees8.getD coreData10.source []) = 10 := by decide

end NNINeighborhoods
