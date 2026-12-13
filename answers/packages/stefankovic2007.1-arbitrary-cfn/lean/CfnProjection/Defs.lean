import Mathlib

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace CfnProjection

abbrev Pattern := Bool × Bool × Bool
abbrev SideTable := Bool × Bool → ℝ

def sign (b : Bool) : ℝ := if b then 1 else -1

def folded (u v w : ℝ) (s : Pattern) : ℝ :=
  let a := sign s.1
  let b := sign s.2.1
  let z := sign s.2.2
  (1 + u * (a + b) + w * a * b + z * v * (1 + a) * (1 + b)) / 8

def foldedUV (p : Pattern → ℝ) : SideTable :=
  fun t => p (t.1, t.2, true) + p (t.1, t.2, false)

def optimumCross (u v w : ℝ) : ℝ := v * (1 + u) ^ 2 / (1 + 2 * u + w)

def fitted (u v w : ℝ) : Pattern → ℝ := folded u (optimumCross u v w) (u ^ 2)

def positiveLaw {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 < p a) ∧ (∑ a, p a) = 1

def score (p q : Pattern → ℝ) : ℝ := ∑ x, p x * Real.log (q x)

def divergence {A : Type} [Fintype A] (p q : A → ℝ) : ℝ :=
  ∑ x, p x * Real.log (p x / q x)

def oddsRatio (p : SideTable) : ℝ :=
  p (true, true) * p (false, false) / (p (true, false) * p (false, true))

def l1Distance (p q : Pattern → ℝ) : ℝ := ∑ x, |p x - q x|

def mixedData (p r : Pattern → ℝ) (α : ℝ) (x : Pattern) : ℝ :=
  (1 - α) * p x + α * r x

def favoredSide (i : Fin 4) : Bool := decide (i = 0 ∨ i = 3)

def splitFidelity (side : Fin 4 → Bool) (a : Fin 4 → ℝ) (b : ℝ)
    (i j : Fin 4) : ℝ :=
  a i * a j * (if side i = side j then 1 else b)

def pairContrast (r : Fin 4 → Fin 4 → ℝ) : ℝ :=
  r 0 3 * r 1 2 - r 0 1 * r 2 3

def perturbationBound (κ «λ» ω : ℝ) : ℝ :=
  let far := κ * «λ» ^ 2 / 8
  min (κ * «λ» * ω / 4) (far / (far + 1 / «λ»))

end CfnProjection
