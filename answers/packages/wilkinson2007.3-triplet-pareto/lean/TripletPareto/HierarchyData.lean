module

public import TripletPareto.Defs

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

abbrev Cluster (X : Type) := X → Prop
abbrev Family (X : Type) := Cluster X → Prop

variable {X : Type}

def Inside (S T : Cluster X) := ∀ x, S x → T x

def Laminar (H : Family X) :=
  ∀ ⦃S T⦄, H S → H T → ∀ x, S x → T x → Inside S T ∨ Inside T S

def Shows (H : Family X) (x y z : X) :=
  ∃ C, H C ∧ C x ∧ C y ∧ ¬ C z

def Binary (H : Family X) :=
  Laminar H ∧ ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
    Shows H x y z ∨ Shows H x z y ∨ Shows H y z x

def Proper (S : Cluster X) :=
  (∃ x y, S x ∧ S y ∧ x ≠ y) ∧ ∃ z, ¬ S z

def SameShape (H K : Family X) := ∀ S, Proper S → (H S ↔ K S)

def Restricts (H : Family X) (a : Taxon → X) (q : Triple) :=
  Shows H (a q.1) (a q.2.1) (a q.2.2)

def side (xs : List X) (C : Cluster X) := xs.filter fun x => decide (C x)

def SideSize (xs : List X) (C : Cluster X) := (side xs C).length

end
end TripletPareto
