import NNINeighborhoods.Core6Data
set_option maxRecDepth 1000000
set_option maxHeartbeats 280000
namespace NNINeighborhoods

theorem universe6_insertion : trees6.toList = insertionTrees 6 := by decide +kernel

theorem universe6_count : trees6.size = 105 := by decide +kernel

theorem universe6_nodup : trees6.toList.Nodup := by decide +kernel

theorem core3_rows_exact : RowsExact 6 trees6 coreData3 := by unfold RowsExact; decide +kernel

theorem core3_certificate : RowConditions coreData3 := by unfold RowConditions; decide +kernel

theorem core3_full_change : fullChangeSix trees6 coreData3 =
    [0, 0, 0, 36, 34, 4] := by decide +kernel

theorem core3_shape_multiplicity : shapeMultiplicity 6 3 trees6 =
    90 := by decide +kernel

theorem core3_source_shape :
    coreShape 6 (trees6.getD coreData3.source []) = 3 := by decide +kernel

theorem core3_diameter_bound :
    ∀ v : Fin coreData3.rows.size, graphLevel coreData3 v ≤ 5 := by decide +kernel

theorem core4_rows_exact : RowsExact 6 trees6 coreData4 := by unfold RowsExact; decide +kernel

theorem core4_certificate : RowConditions coreData4 := by unfold RowConditions; decide +kernel

theorem core4_full_change : fullChangeSix trees6 coreData4 =
    [0, 0, 0, 24, 44, 0] := by decide +kernel

theorem core4_shape_multiplicity : shapeMultiplicity 6 4 trees6 =
    15 := by decide +kernel

theorem core4_source_shape :
    coreShape 6 (trees6.getD coreData4.source []) = 4 := by decide +kernel

theorem core4_diameter_bound :
    ∀ v : Fin coreData4.rows.size, graphLevel coreData4 v ≤ 4 := by decide +kernel

end NNINeighborhoods
