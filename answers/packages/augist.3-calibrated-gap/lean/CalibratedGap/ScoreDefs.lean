module

public import CalibratedGap.Defs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators

namespace CalibratedGap

def totalRows {U : Type} : List (List (Score U)) → List (Score U)
  | [] => [0]
  | b :: bs => (totalRows bs).flatMap fun v => b.map fun w => v+w

def weightAt {U : Type} [Fintype U] [DecidableEq U] (banks : List (List (Score U)))
    (C : Finset U) (hC : C.Nonempty) (d : ℤ) : ℕ :=
  ∑ z ∈ (totalRows banks).toFinset, if gap C hC z = d then histogram (totalRows banks) z else 0

def resampling {L : ℕ} (banks : Fin L → Row) (draw : Fin L → Fin 3) : ℝ :=
  ∏ i : Fin L, (banks i (draw i) : ℝ) / (∑ j : Fin 3, (banks i j : ℝ))

def gapUpper {L : ℕ} (d : ℤ) (banks : Fin L → Row) : ℝ :=
  ∑ draw, if d ≤ tripleGap draw then resampling banks draw else 0

def uniform (Ω : Type) [Fintype Ω] (_ : Ω) : ℝ := (Fintype.card Ω : ℝ)⁻¹

def Law {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) :=
  (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x) = 1

def eventMass {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (e : Ω → Prop) : ℝ := by
  classical
  exact ∑ w, if e w then μ w else 0

end CalibratedGap
