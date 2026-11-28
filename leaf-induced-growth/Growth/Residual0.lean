module
public import Growth.BasePartition
import Mathlib.Tactic
/-! Kernel-evaluated integer comparisons for exceptional pairs. Each reduction
covers at most four right branches to bound temporary kernel memory. -/
@[expose] public section
namespace LeafGrowth
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem checks0_0 : ∀ y ∈ batch0,
    small[0].n ≤ y.n → BaseCases small[0] y := by decide +kernel
private theorem checks0_1 : ∀ y ∈ batch1,
    small[0].n ≤ y.n → BaseCases small[0] y := by decide +kernel
private theorem checks0_2 : ∀ y ∈ batch2,
    small[0].n ≤ y.n → BaseCases small[0] y := by decide +kernel
private theorem checks0_3 : ∀ y ∈ batch3,
    small[0].n ≤ y.n → BaseCases small[0] y := by decide +kernel
private theorem checks0_4 : ∀ y ∈ batch4,
    small[0].n ≤ y.n → BaseCases small[0] y := by decide +kernel
private theorem checks0_5 : ∀ y ∈ batch5,
    small[0].n ≤ y.n → BaseCases small[0] y := by decide +kernel
private theorem checks0_6 : ∀ y ∈ batch6,
    small[0].n ≤ y.n → BaseCases small[0] y := by decide +kernel
theorem residual0 : ∀ y ∈ exceptional, small[0].n ≤ y.n → BaseCases small[0] y :=
  all_batches checks0_0 checks0_1 checks0_2 checks0_3 checks0_4 checks0_5 checks0_6

private theorem checks1_0 : ∀ y ∈ batch0,
    small[1].n ≤ y.n → BaseCases small[1] y := by decide +kernel
private theorem checks1_1 : ∀ y ∈ batch1,
    small[1].n ≤ y.n → BaseCases small[1] y := by decide +kernel
private theorem checks1_2 : ∀ y ∈ batch2,
    small[1].n ≤ y.n → BaseCases small[1] y := by decide +kernel
private theorem checks1_3 : ∀ y ∈ batch3,
    small[1].n ≤ y.n → BaseCases small[1] y := by decide +kernel
private theorem checks1_4 : ∀ y ∈ batch4,
    small[1].n ≤ y.n → BaseCases small[1] y := by decide +kernel
private theorem checks1_5 : ∀ y ∈ batch5,
    small[1].n ≤ y.n → BaseCases small[1] y := by decide +kernel
private theorem checks1_6 : ∀ y ∈ batch6,
    small[1].n ≤ y.n → BaseCases small[1] y := by decide +kernel
theorem residual1 : ∀ y ∈ exceptional, small[1].n ≤ y.n → BaseCases small[1] y :=
  all_batches checks1_0 checks1_1 checks1_2 checks1_3 checks1_4 checks1_5 checks1_6

private theorem checks2_0 : ∀ y ∈ batch0,
    small[2].n ≤ y.n → BaseCases small[2] y := by decide +kernel
private theorem checks2_1 : ∀ y ∈ batch1,
    small[2].n ≤ y.n → BaseCases small[2] y := by decide +kernel
private theorem checks2_2 : ∀ y ∈ batch2,
    small[2].n ≤ y.n → BaseCases small[2] y := by decide +kernel
private theorem checks2_3 : ∀ y ∈ batch3,
    small[2].n ≤ y.n → BaseCases small[2] y := by decide +kernel
private theorem checks2_4 : ∀ y ∈ batch4,
    small[2].n ≤ y.n → BaseCases small[2] y := by decide +kernel
private theorem checks2_5 : ∀ y ∈ batch5,
    small[2].n ≤ y.n → BaseCases small[2] y := by decide +kernel
private theorem checks2_6 : ∀ y ∈ batch6,
    small[2].n ≤ y.n → BaseCases small[2] y := by decide +kernel
theorem residual2 : ∀ y ∈ exceptional, small[2].n ≤ y.n → BaseCases small[2] y :=
  all_batches checks2_0 checks2_1 checks2_2 checks2_3 checks2_4 checks2_5 checks2_6

private theorem checks3_0 : ∀ y ∈ batch0,
    small[3].n ≤ y.n → BaseCases small[3] y := by decide +kernel
private theorem checks3_1 : ∀ y ∈ batch1,
    small[3].n ≤ y.n → BaseCases small[3] y := by decide +kernel
private theorem checks3_2 : ∀ y ∈ batch2,
    small[3].n ≤ y.n → BaseCases small[3] y := by decide +kernel
private theorem checks3_3 : ∀ y ∈ batch3,
    small[3].n ≤ y.n → BaseCases small[3] y := by decide +kernel
private theorem checks3_4 : ∀ y ∈ batch4,
    small[3].n ≤ y.n → BaseCases small[3] y := by decide +kernel
private theorem checks3_5 : ∀ y ∈ batch5,
    small[3].n ≤ y.n → BaseCases small[3] y := by decide +kernel
private theorem checks3_6 : ∀ y ∈ batch6,
    small[3].n ≤ y.n → BaseCases small[3] y := by decide +kernel
theorem residual3 : ∀ y ∈ exceptional, small[3].n ≤ y.n → BaseCases small[3] y :=
  all_batches checks3_0 checks3_1 checks3_2 checks3_3 checks3_4 checks3_5 checks3_6

end LeafGrowth
