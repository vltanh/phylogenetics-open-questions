module

public import CalibratedGap.ReportDefs
public import CalibratedGap.ProductDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

variable {G : Type} [Fintype G] {L : ℕ}

def tiltMoment (p X : G → ℝ) (n : ℕ) (s : ℝ) :=
  ∑ j, p j * (X j)^n * Real.exp (s * X j)

def aggregate (X : Fin L → G → ℝ) (w : Fin L → G) := ∑ i, X i (w i)

def advantage (j x : Fin 3) : ℝ :=
  (if x = j then 1 else 0) - (if x = 0 then 1 else 0)

def singletonP (w : Fin L → Fin 3) :=
  tail (uniform (Fin L → Fin 3)) (fun v => (tripleGap v : ℝ)) (tripleGap w)

def species (j : Fin 3) (δ : ℝ) (x : Fin 3) :=
  (1-δ)/3 + if x = j then δ else 0

def singletonRows (w : Fin L → Fin 3) (i : Fin L) (j : Fin 3) : ℕ :=
  if w i = j then 1 else 0

end CalibratedGap
