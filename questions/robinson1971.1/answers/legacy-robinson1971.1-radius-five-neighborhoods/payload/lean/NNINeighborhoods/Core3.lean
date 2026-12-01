import NNINeighborhoods.Core3Data
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace NNINeighborhoods

theorem universe3_insertion : trees3.toList = insertionTrees 3 := by decide

theorem universe3_count : trees3.size = 1 := by decide

theorem universe3_nodup : trees3.toList.Nodup := by decide

theorem core0_rows_exact : RowsExact 3 trees3 coreData0 := by decide

theorem core0_certificate : RowConditions coreData0 := by decide

theorem core0_full_change : fullChangeSix trees3 coreData0 =
    [1, 0, 0, 0, 0, 0] := by decide

theorem core0_shape_multiplicity : shapeMultiplicity 3 0 trees3 =
    1 := by decide

theorem core0_source_shape :
    coreShape 3 (trees3.getD coreData0.source []) = 0 := by decide

theorem core0_diameter_bound :
    ∀ v : Fin coreData0.rows.size, graphLevel coreData0 v ≤ 0 := by decide

end NNINeighborhoods
