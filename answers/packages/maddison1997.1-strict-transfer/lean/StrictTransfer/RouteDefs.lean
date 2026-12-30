module

public import StrictTransfer.CladeDefs

@[expose] public section

namespace StrictTransfer
open Finset

variable {V : Type*} [PartialOrder V] {L : Type*}
    (leaf : L → V) (x : V) (s : Finset L) (r : V)

/-- Edges on a path from one of the designated leaves to the chosen ancestor. -/
def onRoute : Prop := r < x ∧ ∃ t ∈ s, leaf t ≤ r

end StrictTransfer
