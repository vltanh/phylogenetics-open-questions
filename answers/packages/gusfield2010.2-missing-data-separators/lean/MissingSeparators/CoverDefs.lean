module

public import MissingSeparators.BoundDefs

@[expose] public section

namespace MissingSeparators

variable {n : ℕ}

def Separates {V : Type} (R : V → V → Prop) (S : Set V) (x y : V) :=
  x ∉ S ∧ y ∉ S ∧ ¬ Avoid R S x y

def Cross {V : Type} (R : V → V → Prop) (S T : Set V) :=
  ∃ x ∈ T, ∃ y ∈ T, Separates R S x y

def Covered (S : Set (Vertex n)) (c : Column n) :=
  Separates piAdj S (c,false) (c,true)

def MSPN (Q : Set (Set (Vertex n))) :=
  (∀ S ∈ Q, Legal S ∧ ∃ x y, MinimalSeparator piAdj S x y) ∧
  (∀ S ∈ Q, ∀ T ∈ Q, ¬Cross piAdj S T) ∧ ∀ c, ∃ S ∈ Q, Covered S c

def essential (Q : Set (Set (Vertex n))) := MSPN Q ∧ ∀ P ⊂ Q, ¬MSPN P

def solution (f : Fin n → Bool) : Set (Set (Vertex n)) :=
  {{(Column.source,false)}, cut f}

noncomputable def monoFamily (n : ℕ) := insert ({(Column.target,false)} : Finset (Vertex n)) (separatorFamily n)

def opposed (f g : Fin n → Bool) :=
  (∃ i, f i = true ∧ g i = false) ∧ (∃ i, f i = false ∧ g i = true)

end MissingSeparators
