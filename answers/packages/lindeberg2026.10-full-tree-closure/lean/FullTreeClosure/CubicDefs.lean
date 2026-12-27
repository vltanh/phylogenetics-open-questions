module

public import FullTreeClosure.CircuitDefs

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft
open Finset Relation

structure Cubic (V : Type*) where
  a : V → V
  b : V → V
  c : V → V
  na : ∀ v, a v ≠ v
  nb : ∀ v, b v ≠ v
  nc : ∀ v, c v ≠ v
  ab : ∀ v, a v ≠ b v
  ac : ∀ v, a v ≠ c v
  bc : ∀ v, b v ≠ c v
  symm : ∀ v w, (w = a v ∨ w = b v ∨ w = c v) → v = a w ∨ v = b w ∨ v = c w

namespace Cubic

variable {V : Type*} (G : Cubic V)

def Adj (v w : V) : Prop := w = G.a v ∨ w = G.b v ∨ w = G.c v

def Cover (B : Finset V) : Prop := ∀ v w, G.Adj v w → v ∈ B ∨ w ∈ B

def main (v : V) : V × Bool := (v,false)
def aux (v : V) : V × Bool := (v,true)

def pred : V × Bool → Bool → V × Bool
  | (v,false),false => main (G.a v)
  | (v,false),true => aux v
  | (v,true),false => main (G.b v)
  | (v,true),true => main (G.c v)

def circuit : Circuit (V × Bool) where
  pred := G.pred
  irref := by
    rintro ⟨v,_|_⟩ (_|_) <;> simp [pred,main,aux,G.na]
  split := by
    rintro ⟨v,_|_⟩
    · simp [pred,main,aux]
    simp [pred,main,G.bc]
  outgoing := by
    rintro ⟨v,_|_⟩
    · rcases G.symm v (G.a v) (.inl rfl) with k|k|k
      · exact ⟨main (G.a v),false,congrArg main k.symm⟩
      · exact ⟨aux (G.a v),false,congrArg main k.symm⟩
      exact ⟨aux (G.a v),true,congrArg main k.symm⟩
    exact ⟨main v,true,rfl⟩

variable [DecidableEq V] [Fintype V]

noncomputable def order : OrderOf (Circuit.Leaf (V × Bool)) := G.circuit.order

def encode (B : Finset V) : Finset (Comparison (Circuit.Leaf (V × Bool))) :=
  G.circuit.arcs (B.image main)

noncomputable def decode (A : Finset (Comparison (Circuit.Leaf (V × Bool)))) : Finset V :=
  (Circuit.selected A).image Prod.fst

end Cubic

end FullTreeClosureDraft
