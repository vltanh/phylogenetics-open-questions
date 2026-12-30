module

public import CalibratedGap.ProductDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators

namespace CalibratedGap

def coin (p : ℝ) (b : Bool) := if b then p else 1-p

def hit (b : Bool) := if b then (1:ℝ) else 0

def fraction {R : ℕ} (v : Fin R → Bool) := (∑ i, hit (v i)) / (R:ℝ)

def toss {R : ℕ} (p : ℝ) := joint (β := fun _ : Fin R => Bool) (fun _ => coin p)

def action {Ω : Type} {R : ℕ} (μ p : Ω → ℝ) (v : Ω × (Fin R → Bool)) :=
  μ v.1 * toss (p v.1) v.2

def spike {Ω : Type} [DecidableEq Ω] (x y : Ω) := if x = y then (1:ℝ) else 0

end CalibratedGap
