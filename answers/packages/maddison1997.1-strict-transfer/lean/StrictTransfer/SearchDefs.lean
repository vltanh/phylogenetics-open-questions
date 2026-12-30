module

public import StrictTransfer.CladeDefs
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace StrictTransfer
open Finset

variable {V L : Type*} [PartialOrder V] [DecidableLE V] [DecidableLT V]
    [Fintype V] [Fintype L] [DecidableEq L]
    (leaf : L → V) (root : V) (goal : Finset (Finset L))

def feasible (k : ℕ) : Prop :=
  ∃ w : Word V k, Displays w leaf root goal

/-- Boolean test over a finite set of branch words. -/
def hit (k : ℕ) : Bool := by
  letI : DecidableEq V := fun a b => decidable_of_iff (a ≤ b ∧ b ≤ a) le_antisymm_iff.symm
  letI : Decidable (∃ w : Word V k, Recognizes w leaf root goal) := by
    unfold Recognizes Proper Ordered Touch
    infer_instance
  exact decide (∃ w : Word V k, Recognizes w leaf root goal)

def candidates (b : ℕ) : Finset ℕ := insert (b+1)
  ((range (b+1)).filter (fun k => hit leaf root goal k = true))

def best (b : ℕ) : ℕ :=
  (candidates leaf root goal b).min' (insert_nonempty _ _)

end StrictTransfer
