module

public import LongDeletion.Main

public section

open scoped BigOperators
open Filter LongDeletion

namespace LongDeletionChallenge

theorem geometric_birth_sum (rates : Rates) : HasSum (geometricBirth rates) rates.birth := by
  exact LongDeletion.geometric_birth_sum rates

theorem terminal_deletion_sum (rates : Rates) (suffix : ℕ) (h : 0 < suffix) :
    (∑ j ∈ Finset.range suffix, deletionEventRate rates true suffix j) = rates.totalDeletion := by
  exact LongDeletion.terminal_deletion_sum rates suffix h

theorem jump_row_le {α : Type*} [Fintype α] [DecidableEq α] (rates : Rates) (terminal : Bool) (marker : α)
    (K : ℕ) (x : List α) :
    (∑ y : State α K, jumpRate rates terminal marker K x y.val) ≤ leaveRate rates x.length := by
  exact LongDeletion.jump_row_le rates terminal marker K x

theorem uniform_step_substochastic {α : Type*} [Fintype α] [DecidableEq α] (rates : Rates) (terminal : Bool) (marker : α) (K : ℕ) :
    (∀ x y, 0 ≤ uniformStep rates terminal marker K x y) ∧
      ∀ x, ∑ y, uniformStep rates terminal marker K x y ≤ 1 := by
  exact LongDeletion.uniform_step_substochastic rates terminal marker K

theorem finite_kernel_entry_bounds {α : Type*} [Fintype α] [DecidableEq α] (rates : Rates) (terminal : Bool) (marker : α)
    (K : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : List α) :
    0 ≤ finiteKernel rates terminal marker K t x y ∧
      finiteKernel rates terminal marker K t x y ≤ 1 := by
  exact LongDeletion.finite_kernel_entry_bounds rates terminal marker K t ht x y

theorem uniformizationTail {α : Type*} [Fintype α] [DecidableEq α] (rates : Rates) (terminal : Bool) (marker : α) (K J : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (x y : List α) :
    let truncated := ∑ j ∈ Finset.range (J + 1), finiteTerm rates terminal marker K t x y j
    let visit := finiteKernel rates terminal marker K t x y
    truncated ≤ visit ∧
      visit - truncated ≤ 1 - ∑ j ∈ Finset.range (J + 1), poissonWeight (t * leaveRate rates K) j := by
  exact LongDeletion.uniformizationTail rates terminal marker K J t ht x y

theorem geometric_drift_nonpos (rates : Rates) (y h : ℝ)
    (hy : 1 ≤ y) (hyh : y ≤ h) (hh : h < 1 / (1 - rates.stop)) :
    -((rates.birth * h / (1 - (1 - rates.stop) * h)) * (y - 1) / y) + rates.birth * (y - 1) / (1 - (1 - rates.stop) * y) ≤ 0 := by
  exact LongDeletion.geometric_drift_nonpos rates y h hy hyh hh

theorem exit_bound_tends_to_zero (rates : Rates) (n : ℕ) (t h : ℝ) (hh : 1 < h) :
    Tendsto (fun K => exitBound rates n K t h) atTop (nhds 0) := by
  exact LongDeletion.exit_bound_tends_to_zero rates n t h hh

end LongDeletionChallenge
