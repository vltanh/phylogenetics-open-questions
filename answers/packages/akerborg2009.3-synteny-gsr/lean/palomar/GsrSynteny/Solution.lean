import GsrSynteny.Defs

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace GsrSyntenyChallenge

open GsrSynteny

theorem reset_commutes {n : Nat} (Q : Coeff n) (pi : MarkVec n)
    (rows : ∀ i, ∑ j, Q i j = 0) (stationary : ∀ j, ∑ i, pi i * Q i j = 0) :
    multiply Q (redraw pi) = 0 ∧ multiply (redraw pi) Q = 0 := by
  sorry

theorem marked_kernel_normalized {n : Nat} (P : Coeff n) (pi : MarkVec n)
    (h : ℝ) (nonneg : 0 ≤ h) (p : rowStochastic P) (background : normalized pi) :
    rowStochastic (markedKernel P pi h) := by
  sorry

theorem closed_form_solves_marked_ode {n : Nat} (Q : Coeff n) (P : ℝ → Coeff n)
    (pi : MarkVec n) (birth death : ℝ) (extinction h : ℝ → ℝ)
    (rows : ∀ i, ∑ j, Q i j = 0)
    (background : normalized pi)
    (stationary : ∀ j, ∑ i, pi i * Q i j = 0)
    (propagator : InversionPropagator Q P)
    (h_zero : h 0 = 0)
    (h_deriv : ∀ t, 0 ≤ t → HasDerivAt h (birth * extinction t) t) :
    MarkedODE Q pi birth death extinction (closedPropagator birth death h P pi) := by
  sorry

theorem marked_row_sums {n : Nat} (P : ℝ → Coeff n) (pi : MarkVec n)
    (birth death : ℝ) (h : ℝ → ℝ) (t : ℝ)
    (stochastic : rowStochastic (P t)) (background : normalized pi) :
    ∀ i, ∑ j, closedPropagator birth death h P pi t i j = scalarPropagator birth death h t := by
  sorry

theorem edge_total_variation {n : Nat} (P : Coeff n) (pi : MarkVec n)
    (h : ℝ) (h_nonneg : 0 ≤ h) (i : Fin n) :
    tv (markedKernel P pi h i) (P i) = (1 - Real.exp (-h)) * tv (P i) pi := by
  sorry

theorem duplicate_normalized {n : Nat} (pi : MarkVec n) (p : normalized pi) (a : Fin n) :
    (∀ b c, 0 ≤ duplication pi a b c) ∧ ∑ b, ∑ c, duplication pi a b c = 1 := by
  sorry

theorem upgraded_grid_sum {n : Nat} (pi : MarkVec n) (grid : Grid n) :
    eval pi grid = sumOverMarks pi grid := by
  sorry

theorem original_grid_marginal {n : Nat} (pi founder : MarkVec n) (grid : Grid n)
    (background : normalized pi) (root : normalized founder) (missing : Unobserved grid) :
    dot founder (eval pi grid) = scalarEval grid := by
  sorry

end GsrSyntenyChallenge
