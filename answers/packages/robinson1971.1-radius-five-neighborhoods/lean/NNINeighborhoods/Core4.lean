import NNINeighborhoods.Core4Data
set_option maxRecDepth 1000000
set_option maxHeartbeats 280000
namespace NNINeighborhoods

theorem universe4_insertion : trees4.toList = insertionTrees 4 := by decide +kernel

theorem universe4_count : trees4.size = 3 := by decide +kernel

theorem universe4_nodup : trees4.toList.Nodup := by decide +kernel

theorem core1_rows_exact : RowsExact 4 trees4 coreData1 := by unfold RowsExact; decide +kernel

theorem core1_certificate : RowConditions coreData1 := by unfold RowConditions; decide +kernel

theorem core1_full_change : fullChangeSix trees4 coreData1 =
    [0, 2, 0, 0, 0, 0] := by decide +kernel

theorem core1_shape_multiplicity : shapeMultiplicity 4 1 trees4 =
    3 := by decide +kernel

theorem core1_source_shape :
    coreShape 4 (trees4.getD coreData1.source []) = 1 := by decide +kernel

theorem core1_diameter_bound :
    ∀ v : Fin coreData1.rows.size, graphLevel coreData1 v ≤ 1 := by decide +kernel

end NNINeighborhoods
