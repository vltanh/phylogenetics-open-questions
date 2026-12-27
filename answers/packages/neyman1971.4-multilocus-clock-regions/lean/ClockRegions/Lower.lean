module
public import ClockRegions.Experiment
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {X : Type} [Fintype X]

private lemma affinity_on (p q : X → ℝ) (hp : law p) (hq : law q) (E : X → Prop) :
    eventMass (fun x => Real.sqrt (p x) * Real.sqrt (q x)) E ≤
      Real.sqrt (eventMass p E) := by
  have mass : eventMass q E ≤ 1 := by
    refine le_trans ?_ hq.2.le
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hq.1 x
  have root : Real.sqrt (eventMass q E) ≤ 1 :=
    (Real.sqrt_le_sqrt mass).trans_eq Real.sqrt_one
  calc
    _ ≤ Real.sqrt (eventMass p E) * Real.sqrt (eventMass q E) :=
      Real.sum_sqrt_mul_sqrt_le _ hp.1 hq.1
    _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg _) root

theorem affinity_test (p q : X → ℝ) (hp : law p) (hq : law q) (E : X → Prop) :
    affinity p q ≤ Real.sqrt (eventMass p E) + Real.sqrt (eventMass q (fun x => ¬ E x)) := by
  have split : affinity p q =
      eventMass (fun x => Real.sqrt (p x) * Real.sqrt (q x)) E +
      eventMass (fun x => Real.sqrt (q x) * Real.sqrt (p x)) (fun x => ¬ E x) := by
    rw [affinity, eventMass, eventMass, sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : E x <;> simp [h, mul_comm]
  rw [split]
  exact add_le_add (affinity_on p q hp hq E) (affinity_on q p hq hp (fun x => ¬ E x))

theorem necessary (A B : Family X) (r : ℝ) (E : X → Prop) (err : errors A B r E) :
    AffBound A B (2 * Real.sqrt r) := by
  intro p hp q hq
  rw [two_mul]
  exact (affinity_test p q (A.valid p hp) (B.valid q hq) E).trans
    (add_le_add (Real.sqrt_le_sqrt (err.1 p hp)) (Real.sqrt_le_sqrt (err.2 q hq)))

end ClockRegions
