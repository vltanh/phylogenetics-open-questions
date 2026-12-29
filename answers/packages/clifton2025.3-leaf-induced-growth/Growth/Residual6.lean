module
public import Growth.Residual5
import Mathlib.Tactic
/-! Kernel-evaluated integer comparisons for exceptional pairs. Each reduction
covers at most four right branches to bound temporary kernel memory. -/
@[expose] public section
namespace LeafGrowth
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem checks61_0 : ∀ y ∈ batch0,
    small[61].n ≤ y.n → BaseCases small[61] y := by decide +kernel
private theorem checks61_1 : ∀ y ∈ batch1,
    small[61].n ≤ y.n → BaseCases small[61] y := by decide +kernel
private theorem checks61_2 : ∀ y ∈ batch2,
    small[61].n ≤ y.n → BaseCases small[61] y := by decide +kernel
private theorem checks61_3 : ∀ y ∈ batch3,
    small[61].n ≤ y.n → BaseCases small[61] y := by decide +kernel
private theorem checks61_4 : ∀ y ∈ batch4,
    small[61].n ≤ y.n → BaseCases small[61] y := by decide +kernel
private theorem checks61_5 : ∀ y ∈ batch5,
    small[61].n ≤ y.n → BaseCases small[61] y := by decide +kernel
private theorem checks61_6 : ∀ y ∈ batch6,
    small[61].n ≤ y.n → BaseCases small[61] y := by decide +kernel
theorem residual61 : ∀ y ∈ exceptional, small[61].n ≤ y.n → BaseCases small[61] y :=
  all_batches checks61_0 checks61_1 checks61_2 checks61_3 checks61_4 checks61_5 checks61_6

private theorem checks84_0 : ∀ y ∈ batch0,
    small[84].n ≤ y.n → BaseCases small[84] y := by decide +kernel
private theorem checks84_1 : ∀ y ∈ batch1,
    small[84].n ≤ y.n → BaseCases small[84] y := by decide +kernel
private theorem checks84_2 : ∀ y ∈ batch2,
    small[84].n ≤ y.n → BaseCases small[84] y := by decide +kernel
private theorem checks84_3 : ∀ y ∈ batch3,
    small[84].n ≤ y.n → BaseCases small[84] y := by decide +kernel
private theorem checks84_4 : ∀ y ∈ batch4,
    small[84].n ≤ y.n → BaseCases small[84] y := by decide +kernel
private theorem checks84_5 : ∀ y ∈ batch5,
    small[84].n ≤ y.n → BaseCases small[84] y := by decide +kernel
private theorem checks84_6 : ∀ y ∈ batch6,
    small[84].n ≤ y.n → BaseCases small[84] y := by decide +kernel
theorem residual84 : ∀ y ∈ exceptional, small[84].n ≤ y.n → BaseCases small[84] y :=
  all_batches checks84_0 checks84_1 checks84_2 checks84_3 checks84_4 checks84_5 checks84_6

end LeafGrowth
