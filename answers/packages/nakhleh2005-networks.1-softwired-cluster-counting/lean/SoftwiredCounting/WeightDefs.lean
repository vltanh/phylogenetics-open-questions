module

public import Mathlib

@[expose] public section

namespace SoftwiredAmplification

variable {α : Type*}

def weightedSum (s : Finset α) (score : α → ℕ) (B : ℕ) : ℕ :=
  s.sum (fun a => B ^ score a)

def topCount (s : Finset α) (score : α → ℕ) (D : ℕ) : ℕ :=
  (s.filter (fun a => score a = D)).card

def lowerSum (s : Finset α) (score : α → ℕ) (B D : ℕ) : ℕ :=
  (s.filter (fun a => score a < D)).sum (fun a => B ^ score a)

def cutBit (a b : Bool) : ℕ := if a = b then 0 else 1

def triangleWeight (pivot a b : Bool) : ℕ :=
  cutBit pivot a + cutBit a b + cutBit b pivot

end SoftwiredAmplification
