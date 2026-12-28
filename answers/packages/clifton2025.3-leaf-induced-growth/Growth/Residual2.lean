module
public import Growth.Residual1
import Mathlib.Tactic
/-! Kernel-evaluated integer comparisons for exceptional pairs. Each reduction
covers at most four right branches to bound temporary kernel memory. -/
@[expose] public section
namespace LeafGrowth
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem checks9_0 : ∀ y ∈ batch0,
    small[9].n ≤ y.n → BaseCases small[9] y := by decide +kernel
private theorem checks9_1 : ∀ y ∈ batch1,
    small[9].n ≤ y.n → BaseCases small[9] y := by decide +kernel
private theorem checks9_2 : ∀ y ∈ batch2,
    small[9].n ≤ y.n → BaseCases small[9] y := by decide +kernel
private theorem checks9_3 : ∀ y ∈ batch3,
    small[9].n ≤ y.n → BaseCases small[9] y := by decide +kernel
private theorem checks9_4 : ∀ y ∈ batch4,
    small[9].n ≤ y.n → BaseCases small[9] y := by decide +kernel
private theorem checks9_5 : ∀ y ∈ batch5,
    small[9].n ≤ y.n → BaseCases small[9] y := by decide +kernel
private theorem checks9_6 : ∀ y ∈ batch6,
    small[9].n ≤ y.n → BaseCases small[9] y := by decide +kernel
theorem residual9 : ∀ y ∈ exceptional, small[9].n ≤ y.n → BaseCases small[9] y :=
  all_batches checks9_0 checks9_1 checks9_2 checks9_3 checks9_4 checks9_5 checks9_6

private theorem checks10_0 : ∀ y ∈ batch0,
    small[10].n ≤ y.n → BaseCases small[10] y := by decide +kernel
private theorem checks10_1 : ∀ y ∈ batch1,
    small[10].n ≤ y.n → BaseCases small[10] y := by decide +kernel
private theorem checks10_2 : ∀ y ∈ batch2,
    small[10].n ≤ y.n → BaseCases small[10] y := by decide +kernel
private theorem checks10_3 : ∀ y ∈ batch3,
    small[10].n ≤ y.n → BaseCases small[10] y := by decide +kernel
private theorem checks10_4 : ∀ y ∈ batch4,
    small[10].n ≤ y.n → BaseCases small[10] y := by decide +kernel
private theorem checks10_5 : ∀ y ∈ batch5,
    small[10].n ≤ y.n → BaseCases small[10] y := by decide +kernel
private theorem checks10_6 : ∀ y ∈ batch6,
    small[10].n ≤ y.n → BaseCases small[10] y := by decide +kernel
theorem residual10 : ∀ y ∈ exceptional, small[10].n ≤ y.n → BaseCases small[10] y :=
  all_batches checks10_0 checks10_1 checks10_2 checks10_3 checks10_4 checks10_5 checks10_6

private theorem checks11_0 : ∀ y ∈ batch0,
    small[11].n ≤ y.n → BaseCases small[11] y := by decide +kernel
private theorem checks11_1 : ∀ y ∈ batch1,
    small[11].n ≤ y.n → BaseCases small[11] y := by decide +kernel
private theorem checks11_2 : ∀ y ∈ batch2,
    small[11].n ≤ y.n → BaseCases small[11] y := by decide +kernel
private theorem checks11_3 : ∀ y ∈ batch3,
    small[11].n ≤ y.n → BaseCases small[11] y := by decide +kernel
private theorem checks11_4 : ∀ y ∈ batch4,
    small[11].n ≤ y.n → BaseCases small[11] y := by decide +kernel
private theorem checks11_5 : ∀ y ∈ batch5,
    small[11].n ≤ y.n → BaseCases small[11] y := by decide +kernel
private theorem checks11_6 : ∀ y ∈ batch6,
    small[11].n ≤ y.n → BaseCases small[11] y := by decide +kernel
theorem residual11 : ∀ y ∈ exceptional, small[11].n ≤ y.n → BaseCases small[11] y :=
  all_batches checks11_0 checks11_1 checks11_2 checks11_3 checks11_4 checks11_5 checks11_6

private theorem checks12_0 : ∀ y ∈ batch0,
    small[12].n ≤ y.n → BaseCases small[12] y := by decide +kernel
private theorem checks12_1 : ∀ y ∈ batch1,
    small[12].n ≤ y.n → BaseCases small[12] y := by decide +kernel
private theorem checks12_2 : ∀ y ∈ batch2,
    small[12].n ≤ y.n → BaseCases small[12] y := by decide +kernel
private theorem checks12_3 : ∀ y ∈ batch3,
    small[12].n ≤ y.n → BaseCases small[12] y := by decide +kernel
private theorem checks12_4 : ∀ y ∈ batch4,
    small[12].n ≤ y.n → BaseCases small[12] y := by decide +kernel
private theorem checks12_5 : ∀ y ∈ batch5,
    small[12].n ≤ y.n → BaseCases small[12] y := by decide +kernel
private theorem checks12_6 : ∀ y ∈ batch6,
    small[12].n ≤ y.n → BaseCases small[12] y := by decide +kernel
theorem residual12 : ∀ y ∈ exceptional, small[12].n ≤ y.n → BaseCases small[12] y :=
  all_batches checks12_0 checks12_1 checks12_2 checks12_3 checks12_4 checks12_5 checks12_6

end LeafGrowth
