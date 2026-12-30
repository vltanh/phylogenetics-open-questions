module

public import CalibratedGap.Defs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

variable {d : ℕ}

def DegreeBound (D : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) :=
  ∃ P : Coeff d, (∀ x, eval P x = f x) ∧ (∀ e ∈ P.support, ∀ j, e j ≤ D j)

def pathPolynomial (ell r : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Icc ell (ell+r), x ^ kingmanRate j /
    ∏ k ∈ (Icc ell (ell+r)).erase j, ((kingmanRate k : ℝ) - kingmanRate j)

def historyPolynomial {H : Type} (hs : Finset H) (root : H → ℚ)
    (exitCount mergers : H → Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∑ h ∈ hs, (root h : ℝ) * ∏ j, pathPolynomial (exitCount h j) (mergers h j) (x j)

def gridPoint {k : ℕ} (g : Fin d → Fin (k+1)) (j : Fin d) := ((g j).val : ℝ) / (k : ℝ)

end CalibratedGap
