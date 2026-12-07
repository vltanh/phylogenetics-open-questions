module

public import Mathlib

open scoped BigOperators
@[expose] public noncomputable section
namespace QuartetCompletion

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def copyColor (q : Fin 4 → ZMod 3) : ZMod 3 := ∑ i, q i

def scaffoldColor {m : ℕ} (i : Fin (3 * m)) : ℕ := i.val % 3

def crossSectorPairs (a b c : ℕ) : ℕ := a * b + a * c + b * c

def affectedCopies (s w : ℕ) : ℕ :=
  3 * (s.choose 2 * (w - s) + s.choose 3)

def baseline (v m q : ℕ) : ℕ := 18 * m * v.choose 3 + 54 * q

def roundedScore (v m q missed : ℕ) : ℕ := baseline v m q + 81 * missed

def roundOneType (cost : Fin 3 → ℕ) (representative : Fin 3) : ℕ :=
  ∑ _ : Fin 3, cost representative

end QuartetCompletion
