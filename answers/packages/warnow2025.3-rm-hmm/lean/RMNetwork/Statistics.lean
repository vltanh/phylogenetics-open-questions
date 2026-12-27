module

public import Mathlib

@[expose] public noncomputable section

namespace RMNetwork
open Finset

def guarded (t x : ℝ) : ℤ :=
  if t < x then 1 else if x < -t then -1 else 0

def decideSigns {D I Y : Type} (P : I → MvPolynomial D ℝ)
    (decode : (I → ℤ) → Y) (t : ℝ) (p : D → ℝ) : Y :=
  decode fun i => guarded t (MvPolynomial.eval p (P i))

def average {Ω : Type*} {D : Type} (X : D → ℕ → Ω → ℝ) (r : ℕ) (ω : Ω) (i : D) : ℝ :=
  (∑ j ∈ range (r^6), X i j ω) / (r:ℝ)^6

end RMNetwork
