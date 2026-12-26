module
public import Mathlib
@[expose] public noncomputable section
namespace RateHull
open Finset
open scoped Classical

def lake (f a b : ℝ) := Real.log a / 2 + Real.log b / 2 - Real.log f

def mix {ι : Type} [Fintype ι] (w d : ι → ℝ) := ∑ i, w i * d i

def entry {ι : Type} [Fintype ι] (w : ι → ℝ) (x : ι → ℝ) (t : ℝ) :=
  ∑ i, w i * Real.exp (t * x i)

def scaled {n : ℕ} (c z : Fin n → ℝ) :=
  Matrix.diagonal c * Matrix.vandermonde z

def compatible {X Y Z : Type} (obs : X → Y) (goal : X → Z) (y : Y) : Set Z :=
  goal '' {x | obs x = y}

end RateHull
