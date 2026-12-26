module
public import CoverTransfer.PortDefs
@[expose] public noncomputable section
namespace CoverTransfer
open Finset
open scoped Classical

variable {V C : Type}

abbrev Point (V C : Type) := Option ((V ⊕ C) × Bool)
abbrev Test (V C : Type) := (V ⊕ C) ⊕ (C × Bool)

def value (f : V → Bool) (a : V × Bool) := xor (f a.1) a.2

def literal (a : V × Bool) : Point V C := some (.inl a.1,a.2)

def extra (i : C) (s : Bool) : Point V C := some (.inr i,s)

def sat (x y z : C → V × Bool) (f : V → Bool) :=
  ∀ i, value f (x i) = true ∨ value f (y i) = true ∨ value f (z i) = true

def tests [DecidableEq V] [DecidableEq C] (x y z : C → V × Bool) :
    Test V C → Finset (Point V C)
  | .inl b => {some (b,false),some (b,true)}
  | .inr (i,false) => {literal (x i),literal (y i),extra i false}
  | .inr (i,true) => {extra i true,literal (z i),none}

def colouring (f : V → Bool) (g : C → Bool) : Point V C → Bool
  | none => false
  | some (.inl v,s) => xor (f v) s
  | some (.inr i,s) => xor (g i) s

end CoverTransfer
