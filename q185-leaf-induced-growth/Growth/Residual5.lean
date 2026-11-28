module
public import Growth.Residual4
import Mathlib.Tactic
/-! Kernel-evaluated integer comparisons for exceptional pairs. Each reduction
covers at most four right branches to bound temporary kernel memory. -/
@[expose] public section
namespace LeafGrowth
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem checks33_0 : ∀ y ∈ batch0,
    small[33].n ≤ y.n → BaseCases small[33] y := by decide +kernel
private theorem checks33_1 : ∀ y ∈ batch1,
    small[33].n ≤ y.n → BaseCases small[33] y := by decide +kernel
private theorem checks33_2 : ∀ y ∈ batch2,
    small[33].n ≤ y.n → BaseCases small[33] y := by decide +kernel
private theorem checks33_3 : ∀ y ∈ batch3,
    small[33].n ≤ y.n → BaseCases small[33] y := by decide +kernel
private theorem checks33_4 : ∀ y ∈ batch4,
    small[33].n ≤ y.n → BaseCases small[33] y := by decide +kernel
private theorem checks33_5 : ∀ y ∈ batch5,
    small[33].n ≤ y.n → BaseCases small[33] y := by decide +kernel
private theorem checks33_6 : ∀ y ∈ batch6,
    small[33].n ≤ y.n → BaseCases small[33] y := by decide +kernel
theorem residual33 : ∀ y ∈ exceptional, small[33].n ≤ y.n → BaseCases small[33] y :=
  all_batches checks33_0 checks33_1 checks33_2 checks33_3 checks33_4 checks33_5 checks33_6

private theorem checks38_0 : ∀ y ∈ batch0,
    small[38].n ≤ y.n → BaseCases small[38] y := by decide +kernel
private theorem checks38_1 : ∀ y ∈ batch1,
    small[38].n ≤ y.n → BaseCases small[38] y := by decide +kernel
private theorem checks38_2 : ∀ y ∈ batch2,
    small[38].n ≤ y.n → BaseCases small[38] y := by decide +kernel
private theorem checks38_3 : ∀ y ∈ batch3,
    small[38].n ≤ y.n → BaseCases small[38] y := by decide +kernel
private theorem checks38_4 : ∀ y ∈ batch4,
    small[38].n ≤ y.n → BaseCases small[38] y := by decide +kernel
private theorem checks38_5 : ∀ y ∈ batch5,
    small[38].n ≤ y.n → BaseCases small[38] y := by decide +kernel
private theorem checks38_6 : ∀ y ∈ batch6,
    small[38].n ≤ y.n → BaseCases small[38] y := by decide +kernel
theorem residual38 : ∀ y ∈ exceptional, small[38].n ≤ y.n → BaseCases small[38] y :=
  all_batches checks38_0 checks38_1 checks38_2 checks38_3 checks38_4 checks38_5 checks38_6

private theorem checks43_0 : ∀ y ∈ batch0,
    small[43].n ≤ y.n → BaseCases small[43] y := by decide +kernel
private theorem checks43_1 : ∀ y ∈ batch1,
    small[43].n ≤ y.n → BaseCases small[43] y := by decide +kernel
private theorem checks43_2 : ∀ y ∈ batch2,
    small[43].n ≤ y.n → BaseCases small[43] y := by decide +kernel
private theorem checks43_3 : ∀ y ∈ batch3,
    small[43].n ≤ y.n → BaseCases small[43] y := by decide +kernel
private theorem checks43_4 : ∀ y ∈ batch4,
    small[43].n ≤ y.n → BaseCases small[43] y := by decide +kernel
private theorem checks43_5 : ∀ y ∈ batch5,
    small[43].n ≤ y.n → BaseCases small[43] y := by decide +kernel
private theorem checks43_6 : ∀ y ∈ batch6,
    small[43].n ≤ y.n → BaseCases small[43] y := by decide +kernel
theorem residual43 : ∀ y ∈ exceptional, small[43].n ≤ y.n → BaseCases small[43] y :=
  all_batches checks43_0 checks43_1 checks43_2 checks43_3 checks43_4 checks43_5 checks43_6

private theorem checks44_0 : ∀ y ∈ batch0,
    small[44].n ≤ y.n → BaseCases small[44] y := by decide +kernel
private theorem checks44_1 : ∀ y ∈ batch1,
    small[44].n ≤ y.n → BaseCases small[44] y := by decide +kernel
private theorem checks44_2 : ∀ y ∈ batch2,
    small[44].n ≤ y.n → BaseCases small[44] y := by decide +kernel
private theorem checks44_3 : ∀ y ∈ batch3,
    small[44].n ≤ y.n → BaseCases small[44] y := by decide +kernel
private theorem checks44_4 : ∀ y ∈ batch4,
    small[44].n ≤ y.n → BaseCases small[44] y := by decide +kernel
private theorem checks44_5 : ∀ y ∈ batch5,
    small[44].n ≤ y.n → BaseCases small[44] y := by decide +kernel
private theorem checks44_6 : ∀ y ∈ batch6,
    small[44].n ≤ y.n → BaseCases small[44] y := by decide +kernel
theorem residual44 : ∀ y ∈ exceptional, small[44].n ≤ y.n → BaseCases small[44] y :=
  all_batches checks44_0 checks44_1 checks44_2 checks44_3 checks44_4 checks44_5 checks44_6

end LeafGrowth
