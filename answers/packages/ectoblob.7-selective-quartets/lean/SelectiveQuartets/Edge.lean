module

public import SelectiveQuartets.EdgeDefs

@[expose] public noncomputable section

open SelectiveQuartets

namespace SelectiveQuartetsProof

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem edge_census :
    census = 7011 + 5880 * 100000 + 510 * 100000^2 +
      100000^5 * (243 + 216 * 100000 + 54 * 100000^2) := by
  decide +kernel

theorem star_parameters (q : ℝ) (hq : 0 < q) (hsmall : q ≤ 5/8) :
    let h := 5/q - 4
    4 ≤ h ∧ q/15 + (1-q)/3 = h*(q/15) ∧ (h+4)*(q/15) = 1/3 := by
  dsimp
  have h : 8 ≤ 5/q := (le_div_iff₀ hq).mpr (by linarith)
  refine ⟨by linarith, ?_, ?_⟩ <;> field_simp <;> ring

theorem coalescent_inflation (h : ℝ) (hh : 4 ≤ h) :
    1 / 20 < (243 + 216*h + 54*h^2) / (7011 + 5880*h + 510*h^2) := by
  have h0 : 0 < h := by linarith
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (h-4)]

end SelectiveQuartetsProof
