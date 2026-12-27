module

public import CuttableEncoding.CardDefs

set_option autoImplicit false

@[expose] public section

namespace CuttableEncoding

inductive Point (V I X : Type)
  | base (v : V)
  | mark (x : X)
  | pole (i : I) (level : ℕ) (support : Set X) (side : Bool)

namespace Poles

variable {V I X : Type} (K : Kernel V I) (P : Poles X) (tag : X → I)

def Sibling (x y : X) (d : ℕ) :=
  tag x = tag y ∧ d < P.depth x ∧ d < P.depth y ∧ P.share x y = d ∧ P.order x y = none

def members (x : X) (d : ℕ) : Set X :=
  {y | tag x = tag y ∧ (d < P.share x y ∨ P.Sibling tag x y d)}

def socket (x : X) (d : ℕ) (b : Bool) : Point V I X :=
  if d = P.depth x then .mark x else .pole (tag x) d (P.members tag x d) b

def Valid (p : Point V I X) :=
  (∃ v, p = .base v) ∨ ∃ x d b, d ≤ P.depth x ∧ p = P.socket tag x d b

def Along (x y : X) (d : ℕ) (b : Bool) :=
  tag x = tag y ∧ d ≤ P.depth x ∧ d ≤ P.depth y ∧
  P.share x y = d ∧ P.order x y = some b

def Consecutive (x y : X) (d : ℕ) (b : Bool) :=
  P.Along tag x y d b ∧ ¬∃ z, P.Along tag x z d b ∧ P.Along tag z y d b

def End (x : X) (d : ℕ) (b : Bool) := d ≤ P.depth x ∧ ¬∃ y, P.Along tag x y d b

inductive Arc : Point V I X → Point V I X → Prop
  | plain (x y : V) (e : K.rest.Adj x y) : Arc (.base x) (.base y)
  | outside (x : X) (b : Bool) (e : P.End tag x 0 b) :
      Arc (.base (K.pin (tag x) b)) (P.socket tag x 0 b)
  | inside (x : X) (d : ℕ) (b : Bool) (e : P.End tag x (d+1) b) :
      Arc (P.socket tag x d b) (P.socket tag x (d+1) b)
  | serial (x y : X) (d : ℕ) (b : Bool) (e : P.Consecutive tag x y d b) :
      Arc (P.socket tag x d b) (P.socket tag y d (!b))
  | empty (x : X) (d : ℕ) (b : Bool) (ld : d < P.depth x) (e : ¬∃ y, P.Sibling tag x y d) :
      Arc (P.socket tag x d b) (P.socket tag x d (!b))

abbrev Vertex (V : Type) := {p : Point V I X // P.Valid tag p}

def expand : Graph (P.Vertex tag V) where
  Adj u v := u ≠ v ∧ (Arc K P tag u.val v.val ∨ Arc K P tag v.val u.val)
  symmetric _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless _ h := h.1 rfl

def labels (V : Type) : X ↪ P.Vertex tag V :=
  ⟨fun x => ⟨.mark x, Or.inr ⟨x,P.depth x,false,le_rfl,by simp [socket]⟩⟩,
    fun _ _ e => Point.mark.inj (congrArg Subtype.val e)⟩

def anchor : Kernel Unit Unit := ⟨⊥,fun _ _ => ()⟩

def uniqueTag (X : Type) : X → Unit := fun _ => ()

def anchored : Option X ↪ P.Vertex (uniqueTag X) Unit :=
  ⟨fun t => match t with
    | none => ⟨.base (),Or.inl ⟨(),rfl⟩⟩
    | some x => P.labels (uniqueTag X) Unit x,by
    intro a b e
    have h := congrArg Subtype.val e
    cases a <;> cases b <;> simp [labels] at h ⊢
    exact (P.labels (uniqueTag X) Unit).injective e⟩

end Poles

end CuttableEncoding
