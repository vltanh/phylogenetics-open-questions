module

public import GraphPruning.AggregationDefs
public import Mathlib.Algebra.BigOperators.Field

@[expose] public noncomputable section

namespace GraphPruning.Proof
open Finset

theorem event_mass {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    (pick : I → ℝ) (maps : I → J → K) (old : J → ℝ) :
    ∑ k, childLaw pick maps old k = (∑ i, pick i) * ∑ j, old j := by
  unfold childLaw
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, sum_comm]
  simp

variable {X Y : Type*} [Fintype X] [Fintype Y]
  (C : ClockTable X) (A : ClockTable Y) (w : Y → X → ℝ)

theorem commute_step (h : intertwines C A w) (v : X → ℝ) (y : Y) :
    marginal w (applyTable C v) y = applyTable A (marginal w v) y := by
  simp only [marginal,applyTable,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,h.2]
  simp_rw [sum_mul]
  rw [sum_comm]

theorem commute_power (h : intertwines C A w) (v : X → ℝ) (k : ℕ) :
    marginal w (iterateTable C v k) = iterateTable A (marginal w v) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext y
    simp only [iterateTable, commute_step C A w h, ih]

theorem survival_mass (h : intertwines C A w) (v : X → ℝ) (k : ℕ) (t : ℝ) (y : Y) :
    marginal w (certified C v k t) y = certified A (marginal w v) k t y := by
  unfold marginal
  simp only [certified,h.1,← mul_div_assoc, ← sum_div]
  congr 1
  unfold sectionSum
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  change _ = term t j * iterateTable A (marginal w v) j y
  rw [← commute_power C A w h, marginal, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

end GraphPruning.Proof
