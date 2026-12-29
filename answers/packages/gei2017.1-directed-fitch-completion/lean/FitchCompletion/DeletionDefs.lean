module

public import FitchCompletion.Defs
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

namespace FitchCompletion

open Finset

abbrev Matrix (n : ℕ) := Fin n → Fin n → Bool
abbrev Layout (n : ℕ) := Fin n ≃ Fin n
abbrev Aux (n : ℕ) := Unit ⊕ Fin n × Fin n
abbrev Vertex (n : ℕ) := Fin n ⊕ Aux n

variable {n : ℕ}

def Loopless (G : Matrix n) := ∀ i, G i i = false

def Undirected (G : Matrix n) := Loopless G ∧ ∀ i j, G i j = G j i

def incidence (G : Matrix n) (i j : Fin n) := if G i j then 1 else 0

def demand (G : Matrix n) : ℕ := ∑ i, ∑ j, incidence G i j

def triangular (n : ℕ) := ∑ i : Fin n, i.val

def increment (G : Matrix n) (p : Layout n) (i j : Fin n) : ℕ :=
  if G i j then (p j).val - (p i).val else 0

/-- Directed positive differences sum to the linear arrangement cost on symmetric input. -/
def lengthSum (G : Matrix n) (p : Layout n) := ∑ i, ∑ j, increment G p i j

def arrangement (G : Matrix n) (k : ℕ) : Prop := ∃ p, lengthSum G p ≤ k

def fixedCost (G : Matrix n) := (n+1)*triangular n - demand G

/-- The anchor misses all originals. A pair misses its first member and any requested second. -/
def deletionInput (G : Matrix n) : Digraph (Vertex n)
  | x, .inr y => x ≠ .inr y
  | .inl i, .inl j => i ≠ j
  | .inr (.inl _), .inl _ => False
  | .inr (.inr (i,j)), .inl k => k ≠ i ∧ (G i j = true → k ≠ j)

def level (G : Matrix n) (p : Layout n) : Vertex n → ℕ
  | .inl i => (p i).val
  | .inr (.inl _) => n
  | .inr (.inr (i,j)) => (p i).val + increment G p i j

def fit (G : Matrix n) (p : Layout n) : Digraph (Vertex n)
  | x, .inl y => level G p x < (p y).val
  | x, .inr y => x ≠ .inr y

def Included {V : Type} (H G : Digraph V) := ∀ x y, H x y → G x y

open scoped Classical in
noncomputable def lost {V : Type} (G H : Digraph V) (x y : V) : ℕ :=
  if G x y ∧ ¬H x y then 1 else 0

noncomputable def deletions {V : Type} [Fintype V] (G H : Digraph V) : ℕ :=
  ∑ x, ∑ y, lost G H x y

def Deletion {V : Type} [Fintype V] (G : Digraph V) (k : ℕ) : Prop :=
  ∃ H, Fitch H ∧ Included H G ∧ deletions G H ≤ k

end FitchCompletion
