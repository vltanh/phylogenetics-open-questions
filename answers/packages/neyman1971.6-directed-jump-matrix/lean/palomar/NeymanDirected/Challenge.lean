module

public import NeymanDirected.Defs

@[expose] public section

set_option autoImplicit false

namespace NeymanDirected

open scoped BigOperators

theorem generator_entries {α : Type*} [Fintype α] [DecidableEq α]
    (R : Matrix α α ℝ) (rate : ℝ) (hR : Stochastic R) (hdiag : ∀ i, R i i = 0) :
    (∀ i, generator R rate i i = -rate) ∧
      (∀ i j, i ≠ j → generator R rate i j = rate * R i j) ∧
      ∀ i, ∑ j, generator R rate i j = 0 := by
  sorry

theorem kernel_eq_poisson {α : Type*} [Fintype α] [DecidableEq α]
    (R : Matrix α α ℝ) (rate t : ℝ) :
    kernel R rate t = poissonKernel R (rate * t) := by
  sorry

theorem kernel_stochastic {α : Type*} [Fintype α] [DecidableEq α]
    (R : Matrix α α ℝ) (rate t : ℝ) (hR : Stochastic R) (hr : 0 ≤ rate) (ht : 0 ≤ t) :
    Stochastic (kernel R rate t) := by
  sorry

theorem kernel_zero {α : Type*} [Fintype α] [DecidableEq α]
    (R : Matrix α α ℝ) (rate : ℝ) : kernel R rate 0 = 1 := by
  sorry

theorem classify_equalities {α : Type*} [DecidableEq α] (x : α × α × α) :
    (classify x = .allDistinct ↔ x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2) ∧
    (classify x = .firstDifferent ↔ x.2.1 = x.2.2 ∧ x.1 ≠ x.2.1) ∧
    (classify x = .secondDifferent ↔ x.1 = x.2.2 ∧ x.1 ≠ x.2.1) ∧
    (classify x = .thirdDifferent ↔ x.1 = x.2.1 ∧ x.1 ≠ x.2.2) ∧
    (classify x = .allEqual ↔ x.1 = x.2.1 ∧ x.1 = x.2.2) := by
  sorry

theorem cells_probability {α : Type*} [Fintype α] [DecidableEq α]
    (μ : α → ℝ) (out stem sister : Matrix α α ℝ)
    (hμ : RootLaw μ) (ho : Stochastic out) (ht : Stochastic stem)
    (hs : Stochastic sister) :
    (∀ h : Cell, 0 ≤ cellMass μ out stem sister h) ∧ ∑ h, cellMass μ out stem sister h = 1 := by
  sorry

theorem sister_cells_equal {α : Type*} [Fintype α] [DecidableEq α]
    (μ : α → ℝ) (out stem sister : Matrix α α ℝ) :
    cellMass μ out stem sister .secondDifferent = cellMass μ out stem sister .thirdDifferent := by
  sorry

theorem binary_distinct_cell_zero (μ : Fin 2 → ℝ)
    (out stem sister : Matrix (Fin 2) (Fin 2) ℝ) :
    cellMass μ out stem sister .allDistinct = 0 := by
  sorry

theorem symmetric_kernel {α : Type*} [Fintype α] [DecidableEq α]
    (hsize : 1 < Fintype.card α) (rate t : ℝ) (i j : α) :
    kernel (uniformDestination : Matrix α α ℝ) rate t i j =
      (1 - Real.exp (-(rate * t * (Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1)))) /
          (Fintype.card α : ℝ) +
        (if i = j then Real.exp (-(rate * t * (Fintype.card α : ℝ) /
          ((Fintype.card α : ℝ) - 1))) else 0) := by
  sorry

end NeymanDirected
