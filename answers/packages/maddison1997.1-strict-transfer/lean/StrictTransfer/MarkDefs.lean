module

public import StrictTransfer.CladeDefs

@[expose] public section

namespace StrictTransfer
open Finset

variable {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k)
    {L : Type*} [Fintype L] (leaf : L → V)

def Useful : Prop :=
  ∀ i : Fin k, ∃ t : L, location w (leaf t) i.val ≤ (w i).1

variable [DecidableEq V]

/-- Representatives on sampled tip paths and a witness path for each donor. -/
def anchors (pick : Fin k → V) : Finset V :=
  univ.image leaf ∪ univ.image pick

def Marked (tips : Finset V) (x : V) := ∃ v ∈ tips, v ≤ x

end StrictTransfer
