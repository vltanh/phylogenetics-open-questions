module

public import StrictTransfer.Defs

@[expose] public section

namespace StrictTransfer
open Finset

variable {V I : Type*} [DecidableEq V]

/-- Coverage and convex traces for an index tree, expressed by betweenness. -/
def traces (between : I → I → I → Prop) (B : I → Finset V) : Prop :=
  (∀ x, ∃ i, x ∈ B i) ∧
    ∀ i j h x, between i j h → x ∈ B i → x ∈ B h → x ∈ B j

def together (B : I → Finset V) (x y : V) : Prop := ∃ i, x ∈ B i ∧ y ∈ B i

def layer (s : Finset V) (b : Bool) : Finset (V × Bool) := s.image fun v => (v,b)

def doubleBags (B : I → Finset V) (donors : Finset V) (i : I) :=
  layer (B i) false ∪ layer (B i) true ∪ layer donors true

end StrictTransfer
