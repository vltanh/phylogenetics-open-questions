module
public import Growth.Residual0
import Mathlib.Tactic
/-! Kernel-evaluated integer comparisons for exceptional pairs. Each reduction
covers at most four right branches to bound temporary kernel memory. -/
@[expose] public section
namespace LeafGrowth
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem checks4_0 : ∀ y ∈ batch0,
    small[4].n ≤ y.n → BaseCases small[4] y := by decide +kernel
private theorem checks4_1 : ∀ y ∈ batch1,
    small[4].n ≤ y.n → BaseCases small[4] y := by decide +kernel
private theorem checks4_2 : ∀ y ∈ batch2,
    small[4].n ≤ y.n → BaseCases small[4] y := by decide +kernel
private theorem checks4_3 : ∀ y ∈ batch3,
    small[4].n ≤ y.n → BaseCases small[4] y := by decide +kernel
private theorem checks4_4 : ∀ y ∈ batch4,
    small[4].n ≤ y.n → BaseCases small[4] y := by decide +kernel
private theorem checks4_5 : ∀ y ∈ batch5,
    small[4].n ≤ y.n → BaseCases small[4] y := by decide +kernel
private theorem checks4_6 : ∀ y ∈ batch6,
    small[4].n ≤ y.n → BaseCases small[4] y := by decide +kernel
theorem residual4 : ∀ y ∈ exceptional, small[4].n ≤ y.n → BaseCases small[4] y :=
  all_batches checks4_0 checks4_1 checks4_2 checks4_3 checks4_4 checks4_5 checks4_6

private theorem checks5_0 : ∀ y ∈ batch0,
    small[5].n ≤ y.n → BaseCases small[5] y := by decide +kernel
private theorem checks5_1 : ∀ y ∈ batch1,
    small[5].n ≤ y.n → BaseCases small[5] y := by decide +kernel
private theorem checks5_2 : ∀ y ∈ batch2,
    small[5].n ≤ y.n → BaseCases small[5] y := by decide +kernel
private theorem checks5_3 : ∀ y ∈ batch3,
    small[5].n ≤ y.n → BaseCases small[5] y := by decide +kernel
private theorem checks5_4 : ∀ y ∈ batch4,
    small[5].n ≤ y.n → BaseCases small[5] y := by decide +kernel
private theorem checks5_5 : ∀ y ∈ batch5,
    small[5].n ≤ y.n → BaseCases small[5] y := by decide +kernel
private theorem checks5_6 : ∀ y ∈ batch6,
    small[5].n ≤ y.n → BaseCases small[5] y := by decide +kernel
theorem residual5 : ∀ y ∈ exceptional, small[5].n ≤ y.n → BaseCases small[5] y :=
  all_batches checks5_0 checks5_1 checks5_2 checks5_3 checks5_4 checks5_5 checks5_6

private theorem checks6_0 : ∀ y ∈ batch0,
    small[6].n ≤ y.n → BaseCases small[6] y := by decide +kernel
private theorem checks6_1 : ∀ y ∈ batch1,
    small[6].n ≤ y.n → BaseCases small[6] y := by decide +kernel
private theorem checks6_2 : ∀ y ∈ batch2,
    small[6].n ≤ y.n → BaseCases small[6] y := by decide +kernel
private theorem checks6_3 : ∀ y ∈ batch3,
    small[6].n ≤ y.n → BaseCases small[6] y := by decide +kernel
private theorem checks6_4 : ∀ y ∈ batch4,
    small[6].n ≤ y.n → BaseCases small[6] y := by decide +kernel
private theorem checks6_5 : ∀ y ∈ batch5,
    small[6].n ≤ y.n → BaseCases small[6] y := by decide +kernel
private theorem checks6_6 : ∀ y ∈ batch6,
    small[6].n ≤ y.n → BaseCases small[6] y := by decide +kernel
theorem residual6 : ∀ y ∈ exceptional, small[6].n ≤ y.n → BaseCases small[6] y :=
  all_batches checks6_0 checks6_1 checks6_2 checks6_3 checks6_4 checks6_5 checks6_6

private theorem checks7_0 : ∀ y ∈ batch0,
    small[7].n ≤ y.n → BaseCases small[7] y := by decide +kernel
private theorem checks7_1 : ∀ y ∈ batch1,
    small[7].n ≤ y.n → BaseCases small[7] y := by decide +kernel
private theorem checks7_2 : ∀ y ∈ batch2,
    small[7].n ≤ y.n → BaseCases small[7] y := by decide +kernel
private theorem checks7_3 : ∀ y ∈ batch3,
    small[7].n ≤ y.n → BaseCases small[7] y := by decide +kernel
private theorem checks7_4 : ∀ y ∈ batch4,
    small[7].n ≤ y.n → BaseCases small[7] y := by decide +kernel
private theorem checks7_5 : ∀ y ∈ batch5,
    small[7].n ≤ y.n → BaseCases small[7] y := by decide +kernel
private theorem checks7_6 : ∀ y ∈ batch6,
    small[7].n ≤ y.n → BaseCases small[7] y := by decide +kernel
theorem residual7 : ∀ y ∈ exceptional, small[7].n ≤ y.n → BaseCases small[7] y :=
  all_batches checks7_0 checks7_1 checks7_2 checks7_3 checks7_4 checks7_5 checks7_6

end LeafGrowth
