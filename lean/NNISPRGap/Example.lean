module

public import NNISPRGap.Components
public import NNISPRGap.Doses
public import NNISPRGap.CoreChange
public import NNISPRGap.HeatFive

@[expose] public noncomputable section

namespace NNISPRGap

/-- **Proposition 9** (`prop:moves`). Explicit generating reports, cut law, interchange boundary and move witnesses on five leaves. -/
theorem five_geometry :
    ∃ G : Construction Row Branch Observed Split 5, explicitFive G := by
  obtain ⟨D, S, U, hD, hS, hU⟩ := five_sources
  let G : Construction Row Branch Observed Split 5 := {
    D := D
    edges := by decide
    classes := by decide
    F := report5
    trees := regular_five hD.1
    lift := indexTree
    S := S
    U := U
    left := by rw [extremes.1]; exact hS.1
    right := by rw [extremes.2]; exact hU.1
    labels := five_weights hD hS hU
    k := cuts5
    bath := concrete_blocks
    boundary := boundary5
    away := by rw [extremes.1]; exact degree_five.2
    degree := by rw [degree_five.1]; decide
    leaf := cuts_share
    core := by
      intro T V hT hV h q
      apply edit_five hD _ q
      rwa [listed T hT, listed V hV]
    neighbor := by
      intro x hx
      obtain ⟨hne, hcommon⟩ := (Finset.mem_filter.mp hx).2
      exact Or.inl ⟨shape x, shape_valid x, ⟨hne.symm, hcommon⟩, (row_index x).symm⟩
    repair := fun x ↦ Or.inl ⟨shape x, shape_valid x, (row_index x).symm⟩ }
  exact ⟨G, hD, rfl, rfl, hS, hU, rfl, rfl⟩

end NNISPRGap
