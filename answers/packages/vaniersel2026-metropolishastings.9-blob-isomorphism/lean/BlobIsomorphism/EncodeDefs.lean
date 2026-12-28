module

public import BlobIsomorphism.CoreDefs

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphism

variable {V W C : Type}

abbrev Neighbour (G : Table V C) (x : V) := {y : V // x ≠ y ∧ Adj G x y}

def Trivalent (G : Table V C) : Prop :=
  ∀ x, Nat.card (Neighbour G x) ≤ 3

/-- One dart per ordered endpoint pair of the simple support. -/
abbrev Dart (G : Table V C) :=
  {d : V × V // d.1 ≠ d.2 ∧ Adj G d.1 d.2}

abbrev Node (G : Table V C) := V ⊕ Dart G

abbrev Paint (C : Type) := (C × Weight) ⊕ Weight

def colour (G : Table V C) : Node G → Paint C
  | .inl x => .inl (G.label x, G.edge x x)
  | .inr d => .inr (G.edge d.val.1 d.val.2)

def touch (G : Table V C) : Node G → Node G → Prop
  | .inl _, .inl _ => False
  | .inl x, .inr d => x = d.val.1
  | .inr d, .inl x => d.val.1 = x
  | .inr d, .inr e => d.val.1 = e.val.2 ∧ d.val.2 = e.val.1

abbrev PaintedIso (G : Table V C) (H : Table W C) :=
  {e : Node G ≃ Node H // (∀ u, colour G u = colour H (e u)) ∧
    ∀ u v, touch G u v ↔ touch H (e u) (e v)}

abbrev SimpleMatch (G : Table V C) (H : Table W C) (p : C → Prop) :=
  {_e : PaintedIso (core G p) (core H p) // frame G p = frame H p}

abbrev BlobMatch (G : Network V) (H : Network W) (a : V) (b : W)
    (i : Positions G H a b) :=
  SimpleMatch (blob G a i.val) (blob H b i.val) marked

end BlobIsomorphism
