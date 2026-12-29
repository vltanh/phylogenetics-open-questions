module

public import TransversalSTAR.Projection

@[expose] public section
namespace TransversalSTAR

open scoped BigOperators

noncomputable section

theorem witness_valid : witness.Valid := by
  simp only [witness, Tree.Valid, Tree.leaves, true_and]
  decide +kernel

theorem witness_selected_false : selected (witnessChoice false) = ({0, 2, 3, 4} : Finset (Fin 5)) := by
  decide +kernel

theorem witness_selected_true : selected (witnessChoice true) = ({1, 2, 3, 4} : Finset (Fin 5)) := by
  decide +kernel

theorem witness_pruning_false : witness.retain (selected (witnessChoice false)) =
    some (.fork (.fork (.leaf 0) (.leaf 2)) (.fork (.leaf 3) (.leaf 4))) := by
  rw [witness_selected_false]
  decide +kernel

theorem witness_pruning_true : witness.retain (selected (witnessChoice true)) =
    some (.fork (.fork (.leaf 2) (.leaf 1)) (.fork (.leaf 3) (.leaf 4))) := by
  rw [witness_selected_true]
  decide +kernel

theorem witness_values :
    witnessRaw 0 1 = 7 ∧ witnessRaw 2 3 = 8 ∧ witnessRaw 0 2 = 10 ∧
      witnessProjected 0 1 = 6 ∧ witnessProjected 2 3 = 6 ∧ witnessProjected 0 2 = 8 := by
  have hf (i j : Fin 4) : prunedDepth (witnessChoice false) i j witness =
      Tree.mrcaDepth (witnessChoice false i) (witnessChoice false j)
        (.fork (.fork (.leaf 0) (.leaf 2)) (.fork (.leaf 3) (.leaf 4))) := by
    rw [← depth_after_literal_pruning, witness_pruning_false]
    rfl
  have ht (i j : Fin 4) : prunedDepth (witnessChoice true) i j witness =
      Tree.mrcaDepth (witnessChoice true i) (witnessChoice true j)
        (.fork (.fork (.leaf 2) (.leaf 1)) (.fork (.leaf 3) (.leaf 4))) := by
    rw [← depth_after_literal_pruning, witness_pruning_true]
    rfl
  simp only [witnessRaw, witnessProjected, hf, ht]
  norm_num [witness, witnessChoice, Tree.mrcaDepth, Tree.leaves]

/-- Even a tree-dependent scalar and common offset cannot give this correction. -/
theorem scalar_reweighting_impossible :
    ¬∃ w c : ℝ, ∀ i j : Fin 4, i ≠ j → w * witnessRaw i j + c = witnessProjected i j := by
  rintro ⟨w, c, h⟩
  rcases witness_values with ⟨h01, h23, h02, k01, k23, k02⟩
  have h1 := h 0 1 (by decide)
  have h2 := h 2 3 (by decide)
  have h3 := h 0 2 (by decide)
  rw [h01, k01] at h1
  rw [h23, k23] at h2
  rw [h02, k02] at h3
  linarith

end

end TransversalSTAR
