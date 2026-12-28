module

public import SignedParsimony.Defs

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

def bipartiteCost (E : Energy) (p : Assignment) (middle : Arc → Bool) : ℕ :=
  ∑ e ∈ E.edges, if E.weight e < 0 then (if p e.1 = p e.2 then 1 else 0)
    else (if p e.1 = middle e then 1 else 0) + (if p e.2 = middle e then 1 else 0)

end SignedParsimony
