module

public import RFOrder.MarkDefs

@[expose] public section

namespace RFOrder

open Finset
open scoped Classical

noncomputable def selections {V : Type} [Fintype V] (options : V → Finset V)
    (need : V → Prop) (y : V) : Finset (Finset V) :=
  if need y then (options y).powerset.erase ∅ else (options y).powerset

end RFOrder
