module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fintype.Perm
@[expose] public noncomputable section
namespace GlobalFlips
open Finset
open scoped Classical

variable {X : Type*} [Fintype X] {n : ℕ}

def change (F : Fin n → Equiv.Perm X) (v : X → ℤ) (x : X) (i : Fin n) :=
  v (F i x) - v x

def falls (F : Fin n → Equiv.Perm X) (v : X → ℤ) (x : X) :=
  ∑ i, if change F v x i = -1 then (1 : ℤ) else 0

structure Profile (F : Fin n → Equiv.Perm X) (v : X → ℤ) : Prop where
  pos : ∀ x, 0 ≤ v x
  lip : ∀ x i, -1 ≤ change F v x i ∧ change F v x i ≤ 1
  cap : ∀ x, falls F v x ≤ 2 * v x
  drift : ∀ x, (n : ℤ) - 4 * v x ≤ ∑ i, change F v x i

def gain (t s : X → ℤ) (j : ℤ) (x : X) :=
  if t x = j then max (s x - t x) 0 else 0

def mass (t s : X → ℤ) (j : ℤ) := ∑ x, gain t s j x

def gap (t s : X → ℤ) (k : ℤ) :=
  ∑ x, if t x = k then s x - t x else 0

def shortfall (t : X → ℤ) (k : ℤ) := ∑ x, max (k - t x) 0

def upstream (t s : X → ℤ) (j : ℤ) (x y : X) :=
  if t x = j ∧ j < s x then s y - s x +
    (if t y = j + 1 then s x - j - 1 else 0) else 0

def reversal (t s : X → ℤ) (j : ℤ) (x y : X) :=
  if t x = j - 1 ∧ j + 2 ≤ s x ∧ s y - s x = -1 then (1 : ℤ) else 0

structure Pair (F : Fin n → Equiv.Perm X) (t s : X → ℤ) : Prop where
  inv : ∀ i x, F i (F i x) = x
  left : Profile F t
  right : Profile F s
  base : ∀ x, t x = 0 → s x = 0
  split : ∃ x, t x = 1 ∧ 2 ≤ s x
  equal : ∀ j, shortfall t j = shortfall s j

end GlobalFlips
