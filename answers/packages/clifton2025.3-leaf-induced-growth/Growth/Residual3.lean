module
public import Growth.Residual2
import Mathlib.Tactic
/-! Kernel-evaluated integer comparisons for exceptional pairs. Each reduction
covers at most four right branches to bound temporary kernel memory. -/
@[expose] public section
namespace LeafGrowth
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem checks13_0 : ∀ y ∈ batch0,
    small[13].n ≤ y.n → BaseCases small[13] y := by decide +kernel
private theorem checks13_1 : ∀ y ∈ batch1,
    small[13].n ≤ y.n → BaseCases small[13] y := by decide +kernel
private theorem checks13_2 : ∀ y ∈ batch2,
    small[13].n ≤ y.n → BaseCases small[13] y := by decide +kernel
private theorem checks13_3 : ∀ y ∈ batch3,
    small[13].n ≤ y.n → BaseCases small[13] y := by decide +kernel
private theorem checks13_4 : ∀ y ∈ batch4,
    small[13].n ≤ y.n → BaseCases small[13] y := by decide +kernel
private theorem checks13_5 : ∀ y ∈ batch5,
    small[13].n ≤ y.n → BaseCases small[13] y := by decide +kernel
private theorem checks13_6 : ∀ y ∈ batch6,
    small[13].n ≤ y.n → BaseCases small[13] y := by decide +kernel
theorem residual13 : ∀ y ∈ exceptional, small[13].n ≤ y.n → BaseCases small[13] y :=
  all_batches checks13_0 checks13_1 checks13_2 checks13_3 checks13_4 checks13_5 checks13_6

private theorem checks16_0 : ∀ y ∈ batch0,
    small[16].n ≤ y.n → BaseCases small[16] y := by decide +kernel
private theorem checks16_1 : ∀ y ∈ batch1,
    small[16].n ≤ y.n → BaseCases small[16] y := by decide +kernel
private theorem checks16_2 : ∀ y ∈ batch2,
    small[16].n ≤ y.n → BaseCases small[16] y := by decide +kernel
private theorem checks16_3 : ∀ y ∈ batch3,
    small[16].n ≤ y.n → BaseCases small[16] y := by decide +kernel
private theorem checks16_4 : ∀ y ∈ batch4,
    small[16].n ≤ y.n → BaseCases small[16] y := by decide +kernel
private theorem checks16_5 : ∀ y ∈ batch5,
    small[16].n ≤ y.n → BaseCases small[16] y := by decide +kernel
private theorem checks16_6 : ∀ y ∈ batch6,
    small[16].n ≤ y.n → BaseCases small[16] y := by decide +kernel
theorem residual16 : ∀ y ∈ exceptional, small[16].n ≤ y.n → BaseCases small[16] y :=
  all_batches checks16_0 checks16_1 checks16_2 checks16_3 checks16_4 checks16_5 checks16_6

private theorem checks17_0 : ∀ y ∈ batch0,
    small[17].n ≤ y.n → BaseCases small[17] y := by decide +kernel
private theorem checks17_1 : ∀ y ∈ batch1,
    small[17].n ≤ y.n → BaseCases small[17] y := by decide +kernel
private theorem checks17_2 : ∀ y ∈ batch2,
    small[17].n ≤ y.n → BaseCases small[17] y := by decide +kernel
private theorem checks17_3 : ∀ y ∈ batch3,
    small[17].n ≤ y.n → BaseCases small[17] y := by decide +kernel
private theorem checks17_4 : ∀ y ∈ batch4,
    small[17].n ≤ y.n → BaseCases small[17] y := by decide +kernel
private theorem checks17_5 : ∀ y ∈ batch5,
    small[17].n ≤ y.n → BaseCases small[17] y := by decide +kernel
private theorem checks17_6 : ∀ y ∈ batch6,
    small[17].n ≤ y.n → BaseCases small[17] y := by decide +kernel
theorem residual17 : ∀ y ∈ exceptional, small[17].n ≤ y.n → BaseCases small[17] y :=
  all_batches checks17_0 checks17_1 checks17_2 checks17_3 checks17_4 checks17_5 checks17_6

private theorem checks18_0 : ∀ y ∈ batch0,
    small[18].n ≤ y.n → BaseCases small[18] y := by decide +kernel
private theorem checks18_1 : ∀ y ∈ batch1,
    small[18].n ≤ y.n → BaseCases small[18] y := by decide +kernel
private theorem checks18_2 : ∀ y ∈ batch2,
    small[18].n ≤ y.n → BaseCases small[18] y := by decide +kernel
private theorem checks18_3 : ∀ y ∈ batch3,
    small[18].n ≤ y.n → BaseCases small[18] y := by decide +kernel
private theorem checks18_4 : ∀ y ∈ batch4,
    small[18].n ≤ y.n → BaseCases small[18] y := by decide +kernel
private theorem checks18_5 : ∀ y ∈ batch5,
    small[18].n ≤ y.n → BaseCases small[18] y := by decide +kernel
private theorem checks18_6 : ∀ y ∈ batch6,
    small[18].n ≤ y.n → BaseCases small[18] y := by decide +kernel
theorem residual18 : ∀ y ∈ exceptional, small[18].n ≤ y.n → BaseCases small[18] y :=
  all_batches checks18_0 checks18_1 checks18_2 checks18_3 checks18_4 checks18_5 checks18_6

end LeafGrowth
