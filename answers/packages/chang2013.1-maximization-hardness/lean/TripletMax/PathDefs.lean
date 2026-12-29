module

public import TripletMax.CladeDefs
public import Mathlib.Algebra.Ring.Nat

@[expose] public section

namespace TripletMax

open Finset

def Priced (w : Price) (H : Finset Clade) : Prop :=
  ∀ A, A ∈ H ↔ w A ≠ 0

/-- Unit extension paths, with zero prices at every strict internal state. -/
def safe (w : Price) (A B : Clade) : ℕ :=
  if A = B then 1 else
  ∑ x ∈ B \ A, if _ : x ∈ B then
    if B.erase x = A ∨ w (B.erase x) = 0 then safe w A (B.erase x) else 0
    else 0
termination_by B.card
decreasing_by
  exact card_erase_lt_of_mem ‹x ∈ B›

def stepCost (w : Price) (A B : Clade) (x : ℕ) : ℕ :=
  if B.erase x = A ∨ w (B.erase x) = 0 then safe w A (B.erase x) else 0

def ways (A B : Clade) : ℕ := (B \ A).card.factorial

def between (H : Finset Clade) (A B : Clade) : Finset Clade :=
  H.filter fun C => A ⊂ C ∧ C ⊂ B

end TripletMax
