module
public import Growth.Residual3
import Mathlib.Tactic
/-! Kernel-evaluated integer comparisons for exceptional pairs. Each reduction
covers at most four right branches to bound temporary kernel memory. -/
@[expose] public section
namespace LeafGrowth
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem checks19_0 : ∀ y ∈ batch0,
    small[19].n ≤ y.n → BaseCases small[19] y := by decide +kernel
private theorem checks19_1 : ∀ y ∈ batch1,
    small[19].n ≤ y.n → BaseCases small[19] y := by decide +kernel
private theorem checks19_2 : ∀ y ∈ batch2,
    small[19].n ≤ y.n → BaseCases small[19] y := by decide +kernel
private theorem checks19_3 : ∀ y ∈ batch3,
    small[19].n ≤ y.n → BaseCases small[19] y := by decide +kernel
private theorem checks19_4 : ∀ y ∈ batch4,
    small[19].n ≤ y.n → BaseCases small[19] y := by decide +kernel
private theorem checks19_5 : ∀ y ∈ batch5,
    small[19].n ≤ y.n → BaseCases small[19] y := by decide +kernel
private theorem checks19_6 : ∀ y ∈ batch6,
    small[19].n ≤ y.n → BaseCases small[19] y := by decide +kernel
theorem residual19 : ∀ y ∈ exceptional, small[19].n ≤ y.n → BaseCases small[19] y :=
  all_batches checks19_0 checks19_1 checks19_2 checks19_3 checks19_4 checks19_5 checks19_6

private theorem checks21_0 : ∀ y ∈ batch0,
    small[21].n ≤ y.n → BaseCases small[21] y := by decide +kernel
private theorem checks21_1 : ∀ y ∈ batch1,
    small[21].n ≤ y.n → BaseCases small[21] y := by decide +kernel
private theorem checks21_2 : ∀ y ∈ batch2,
    small[21].n ≤ y.n → BaseCases small[21] y := by decide +kernel
private theorem checks21_3 : ∀ y ∈ batch3,
    small[21].n ≤ y.n → BaseCases small[21] y := by decide +kernel
private theorem checks21_4 : ∀ y ∈ batch4,
    small[21].n ≤ y.n → BaseCases small[21] y := by decide +kernel
private theorem checks21_5 : ∀ y ∈ batch5,
    small[21].n ≤ y.n → BaseCases small[21] y := by decide +kernel
private theorem checks21_6 : ∀ y ∈ batch6,
    small[21].n ≤ y.n → BaseCases small[21] y := by decide +kernel
theorem residual21 : ∀ y ∈ exceptional, small[21].n ≤ y.n → BaseCases small[21] y :=
  all_batches checks21_0 checks21_1 checks21_2 checks21_3 checks21_4 checks21_5 checks21_6

private theorem checks22_0 : ∀ y ∈ batch0,
    small[22].n ≤ y.n → BaseCases small[22] y := by decide +kernel
private theorem checks22_1 : ∀ y ∈ batch1,
    small[22].n ≤ y.n → BaseCases small[22] y := by decide +kernel
private theorem checks22_2 : ∀ y ∈ batch2,
    small[22].n ≤ y.n → BaseCases small[22] y := by decide +kernel
private theorem checks22_3 : ∀ y ∈ batch3,
    small[22].n ≤ y.n → BaseCases small[22] y := by decide +kernel
private theorem checks22_4 : ∀ y ∈ batch4,
    small[22].n ≤ y.n → BaseCases small[22] y := by decide +kernel
private theorem checks22_5 : ∀ y ∈ batch5,
    small[22].n ≤ y.n → BaseCases small[22] y := by decide +kernel
private theorem checks22_6 : ∀ y ∈ batch6,
    small[22].n ≤ y.n → BaseCases small[22] y := by decide +kernel
theorem residual22 : ∀ y ∈ exceptional, small[22].n ≤ y.n → BaseCases small[22] y :=
  all_batches checks22_0 checks22_1 checks22_2 checks22_3 checks22_4 checks22_5 checks22_6

private theorem checks32_0 : ∀ y ∈ batch0,
    small[32].n ≤ y.n → BaseCases small[32] y := by decide +kernel
private theorem checks32_1 : ∀ y ∈ batch1,
    small[32].n ≤ y.n → BaseCases small[32] y := by decide +kernel
private theorem checks32_2 : ∀ y ∈ batch2,
    small[32].n ≤ y.n → BaseCases small[32] y := by decide +kernel
private theorem checks32_3 : ∀ y ∈ batch3,
    small[32].n ≤ y.n → BaseCases small[32] y := by decide +kernel
private theorem checks32_4 : ∀ y ∈ batch4,
    small[32].n ≤ y.n → BaseCases small[32] y := by decide +kernel
private theorem checks32_5 : ∀ y ∈ batch5,
    small[32].n ≤ y.n → BaseCases small[32] y := by decide +kernel
private theorem checks32_6 : ∀ y ∈ batch6,
    small[32].n ≤ y.n → BaseCases small[32] y := by decide +kernel
theorem residual32 : ∀ y ∈ exceptional, small[32].n ≤ y.n → BaseCases small[32] y :=
  all_batches checks32_0 checks32_1 checks32_2 checks32_3 checks32_4 checks32_5 checks32_6

end LeafGrowth
