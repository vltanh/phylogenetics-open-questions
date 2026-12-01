module

public import FilteredFibres.Main

@[expose] public section

namespace FilteredFibres

theorem witnessA_interior : Interior witnessA := by norm_num [Interior, witnessA]
theorem witnessB_interior : Interior witnessB := by norm_num [Interior, witnessB]
theorem witnessA_symmetric : Symmetric witnessA := ⟨rfl, rfl⟩
theorem witnessB_symmetric : Symmetric witnessB := ⟨rfl, rfl⟩

theorem witness_data : data (coords witnessA) = ⟨9/7, 9/7, 0, 275/147⟩ ∧
    data (coords witnessB) = ⟨9/7, 9/7, 0, 275/147⟩ := by
  norm_num [data, coords, witnessA, witnessB, amplitude, cross]

theorem witness_raw_probabilities : probability witnessA (pairPattern 2) = 441/20000 ∧
    probability witnessB (pairPattern 2) = 9/512 := by
  rw [pruning_table witnessA witnessA_symmetric, pruning_table witnessB witnessB_symmetric]
  norm_num [coords, witnessA, witnessB, amplitude, patternClass]

theorem exact_rational_witness : witnessA ≠ witnessB ∧
    filtered witnessA = filtered witnessB ∧
    probability witnessA (pairPattern 2) ≠ probability witnessB (pairPattern 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hh := congrArg Params.a h
    norm_num [witnessA, witnessB] at hh
  · exact filtered_eq_of_data_eq witnessA_interior witnessB_interior
      witnessA_symmetric witnessB_symmetric (witness_data.1.trans witness_data.2.symm)
  · rw [pruning_table witnessA witnessA_symmetric, pruning_table witnessB witnessB_symmetric]
    norm_num [coords, witnessA, witnessB, amplitude, patternClass]

end FilteredFibres
