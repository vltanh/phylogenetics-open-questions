import NNINeighborhoods.Core5Data
set_option maxRecDepth 1000000
set_option maxHeartbeats 280000
namespace NNINeighborhoods

theorem universe5_insertion : trees5.toList = insertionTrees 5 := by decide +kernel

theorem universe5_count : trees5.size = 15 := by decide +kernel

theorem universe5_nodup : trees5.toList.Nodup := by decide +kernel

theorem core2_rows_exact : RowsExact 5 trees5 coreData2 := by unfold RowsExact; decide +kernel

theorem core2_certificate : RowConditions coreData2 := by unfold RowConditions; decide +kernel

theorem core2_full_change : fullChangeSix trees5 coreData2 =
    [0, 0, 8, 2, 0, 0] := by decide +kernel

theorem core2_shape_multiplicity : shapeMultiplicity 5 2 trees5 =
    15 := by decide +kernel

theorem core2_source_shape :
    coreShape 5 (trees5.getD coreData2.source []) = 2 := by decide +kernel

theorem core2_diameter_bound :
    ∀ v : Fin coreData2.rows.size, graphLevel coreData2 v ≤ 3 := by decide +kernel

end NNINeighborhoods
