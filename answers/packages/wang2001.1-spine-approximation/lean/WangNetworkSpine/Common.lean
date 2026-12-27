module

public import WangNetworkSpine.Defs

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m : ℕ} {M : Matrix n m} {parts : Finset (Sites m)}
  {C D R : Sites m} {x y a b z : Fin m} {i j : Fin n}
  {A B Y : Labels n}

variable {N : Network n m} {v w : Fin N.size}
  {J : Labels n} {T : Finset (Sites m)}

def Witness (M : Matrix n m) (J : Labels n) (x y : Fin m) :=
  (∃ i ∈ J, x ∈ M.row i ∧ y ∈ M.row i) ∧
  (∃ i ∈ J, x ∈ M.row i ∧ y ∉ M.row i) ∧
  (∃ i ∈ J, y ∈ M.row i ∧ x ∉ M.row i)

def visible (M : Matrix n m) (J : Labels n) (C : Sites m) :=
  ∃ x ∈ C, ∃ y ∈ C, Witness M J x y

def separated (M : Matrix n m) (T : Finset (Sites m)) :=
  ∀ C ∈ T, ∀ D ∈ T, C ≠ D →
    (∃ R, componentUnion M C ⊆ fibre M D R) ∨ (∃ R, componentUnion M D ⊆ fibre M C R)

def aggregate (M : Matrix n m) (parts : Finset (Sites m)) :=
  ∑ C ∈ nontrivial parts, ((projections M C).card - 2 - C.card)

def recodes {j : ℕ} (M : Matrix n m) (R : Matrix n j) (f : Fin j → Option (Fin m)) :=
  ∀ i y, y ∈ R.row i ↔ ∃ x, f y = some x ∧ x ∈ M.row i

end
end WangNetworkSpineChallenge
