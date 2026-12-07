import TreeCapacity.Defs

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace TreeCapacity

/-- A feasible packing charges each original resource at most once. -/
theorem resourcePackingBound {R E : Type*} [Fintype R] [Fintype E] [DecidableEq E]
    (support : R → Finset E) (weight subcost : R → ℝ) (charge : E → ℝ)
    (hPack : CapacityFeasible support weight) (hCharge : ∀ e, 0 ≤ charge e)
    (hSub : ∀ r, subcost r ≤ (support r).sum charge) :
    (∑ r, weight r * subcost r) ≤ ∑ e, charge e := by
  classical
  have expand (r : R) : (support r).sum charge = ∑ e, if e ∈ support r then charge e else 0 := by
    simp [sum_ite_mem]
  calc
    _ ≤ ∑ r, weight r * (support r).sum charge :=
      sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hSub r) (hPack.1 r)
    _ = ∑ e, Loads support weight e * charge e := by
      simp_rw [expand, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      unfold Loads
      rw [sum_mul]
      refine sum_congr rfl fun r _ => ?_
      by_cases h : e ∈ support r <;> simp [h]
    _ ≤ _ := sum_le_sum fun e _ => by simpa using mul_le_mul_of_nonneg_right (hPack.2 e) (hCharge e)

/-- A single resource of unit cost witnesses any overload of that resource. -/
theorem overloadedConcentratedResource {R E : Type*} [Fintype R] [DecidableEq E]
    (support : R → Finset E) (weight : R → ℝ) (e : E)
    (hOver : 1 < Loads support weight e) :
    (1 : ℝ) < ∑ r, weight r * (if e ∈ support r then 1 else 0) := by
  simpa [Loads, mul_ite] using hOver

/-- An earlier table's conditional minimum bounds every compatible through-cost. -/
theorem overlapConditioning {Y Z : Type*} (π : Y → Z) (through : Y → ℝ)
    (x : Z) (value : ℝ) (y : Y)
    (hAgree : π y = x)
    (hMin : IsLeast (through '' {z : Y | π z = x}) value) : value ≤ through y := by
  exact hMin.2 ⟨y, hAgree, rfl⟩

/-- Conditioning and feasible packing preserve the common full alignment budget. -/
theorem packedCandidateWithinBudget {R E : Type*} [Fintype R] [Fintype E] [DecidableEq E]
    (support : R → Finset E) (weight conditional projected : R → ℝ)
    (charge : E → ℝ) (U : ℝ)
    (hPack : CapacityFeasible support weight) (hCharge : ∀ e, 0 ≤ charge e)
    (hProjection : ∀ r, projected r ≤ (support r).sum charge)
    (hConditional : ∀ r, conditional r ≤ projected r)
    (hBudget : (∑ e, charge e) ≤ U) :
    (∑ r, weight r * conditional r) ≤ U := by
  exact (resourcePackingBound support weight conditional charge hPack hCharge
    (fun r => (hConditional r).trans (hProjection r))).trans hBudget

/-- Preservation under the prior stages yields preservation at every stage. -/
theorem stagePreservation {A V : Type*}
    (project : A → ℕ → Set V) (admitted : ℕ → Set V) (cost : A → ℝ) (U : ℝ)
    (hStep : ∀ level, (∀ m < level, Preserves project admitted cost U m) →
       Preserves project admitted cost U level) :
    ∀ level, Preserves project admitted cost U level := by
  intro level
  induction level using Nat.strong_induction_on with
  | ind level ih => exact hStep level ih

/-- Retaining the budget-feasible alignments preserves the global optimal value. -/
theorem exactBudgetRestriction {A : Type*}
    (cost : A → ℝ) (retained : Set A) (incumbent opt restricted : A)
    (hGlobal : ∀ a, cost opt ≤ cost a)
    (hCoverage : ∀ a, cost a ≤ cost incumbent → a ∈ retained)
    (hRestricted : ∀ a ∈ retained, cost restricted ≤ cost a) :
    cost restricted = cost opt := by
  exact le_antisymm (hRestricted opt (hCoverage opt (hGlobal incumbent))) (hGlobal restricted)

/-- Every pair occurs in the same number of fixed-size row projections. -/
theorem weightedProjectionMultiplicity {n k : ℕ} (cost : Rows n → ℝ)
    (hk : 2 ≤ k) (_hn : k ≤ n) :
    (Finset.powersetCard k (Finset.univ : Rows n)).sum
      (fun S => (subjectPairs n).sum (fun pair => if pair ⊆ S then cost pair else 0)) =
    (Nat.choose (n - 2) (k - 2) : ℝ) * (subjectPairs n).sum cost := by
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro pair hp
  have card : pair.card = 2 := (mem_powersetCard.mp hp).2
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 1
  rw [card_filter_powersetCard_subset pair univ k (subset_univ _) (card ▸ hk), card]
  simp

/-- A fixed per-emission offset depends only on the total counts of the two rows. -/
theorem linearEmissionShift {X : Type*} [Fintype X]
    (cost first second : X → ℝ) (amount n m : ℝ)
    (hFirst : (∑ x, first x) = n) (hSecond : (∑ x, second x) = m) :
    (∑ x, (cost x + amount * (first x + second x))) =
      (∑ x, cost x) + amount * (n + m) := by
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, hFirst, hSecond]

end TreeCapacity
