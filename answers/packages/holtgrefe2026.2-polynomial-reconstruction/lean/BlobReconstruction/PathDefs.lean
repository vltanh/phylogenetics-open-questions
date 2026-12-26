module

public import BlobReconstruction.Defs

@[expose] public section

namespace BlobReconstruction

/-- The target vertices and arcs traversed by a directed walk.
A strictly increasing vertex numbering makes the walk simple. -/
inductive Leg {V : Type*} (E : V → V → Prop) :
    V → V → Set V → Set (V × V) → Prop
  | stop (u) : Leg E u u ∅ ∅
  | step {u v w A F} (prior : Leg E u v A F) (arc : E v w) :
    Leg E u w (insert w A) (insert (v,w) F)

/-- Union of arcs on paths made of two legs with disjoint target sets. -/
def wedges {V : Type*} (E : V → V → Prop) (b z : V) : Set (V × V) :=
  {e | ∃ c A B F G, Leg E c b A F ∧ Leg E c z B G ∧ Disjoint A B ∧ e ∈ F ∪ G}

end BlobReconstruction
