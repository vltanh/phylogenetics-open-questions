module

public import CuttableEncoding.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

@[expose] public section

namespace CuttableEncoding

structure Kernel (V I : Type) where
  rest : SimpleGraph V
  pin : I → Bool → V

namespace Kernel

variable {V W I : Type} (K : Kernel V I) (J : Kernel W I)

def Regular : Prop :=
  (∀ i, K.pin i false ≠ K.pin i true) ∧ K.rest.IsAcyclic ∧
  ∀ v, (∃ i b, v = K.pin i b) ∨ ∃ x y, K.rest.Adj v x ∧ K.rest.Adj v y ∧ x ≠ y

def link : V ⊕ I → V ⊕ I → Prop
  | .inl a, .inl b => K.rest.Adj a b
  | .inl a, .inr i | .inr i, .inl a => a = K.pin i false ∨ a = K.pin i true
  | .inr _, .inr _ => False

def whole : SimpleGraph (V ⊕ I) where
  Adj := K.link
  symm := ⟨by
    intro a b e
    cases a <;> cases b
    · exact (show K.rest.Adj _ _ from e).symm
    all_goals exact e⟩
  loopless := ⟨by rintro (x|i); exact K.rest.loopless.irrefl x; exact id⟩

def Flip (s b : Bool) : Bool := s ^^ b

def Place (e : V ⊕ I ≃ W ⊕ I) (f : I → Bool) (i : I) : Prop :=
  e (.inr i) = .inr i ∧ ∀ b, e (.inl (K.pin i b)) = .inl (J.pin i (Flip (f i) b))

def Reads (ordered : I → Prop) : Prop :=
  ∀ a b c d : I, ∃ (e : V ⊕ I ≃ W ⊕ I) (f : I → Bool),
    (∀ x y, K.whole.Adj x y ↔ J.whole.Adj (e x) (e y)) ∧
    K.Place J e f a ∧ K.Place J e f b ∧ K.Place J e f c ∧ K.Place J e f d ∧
    (a = b → ordered a → f a = false) ∧ (c = d → ordered c → f c = false)

def Aligned (ordered : I → Prop) : Prop :=
  ∃ (e : V ≃ W) (f : I → Bool), (∀ x y, K.rest.Adj x y ↔ J.rest.Adj (e x) (e y)) ∧
    (∀ i b, e (K.pin i b) = J.pin i (Flip (f i) b)) ∧ ∀ i, ordered i → f i = false

end Kernel

end CuttableEncoding
