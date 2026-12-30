module

public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace FitchCompletion
abbrev Digraph (V : Type) := V → V → Prop

/-- Prefix-free leaf addresses encode the finite rooted trie. Marked nonempty
prefixes label their entering edges 1. Other edges have label 0. -/
structure MarkedTree (V : Type) where
  path : V → List Nat
  prefix_free : ∀ x y, path x <+: path y → x = y
  marks : List (List Nat)

/-- A 1-edge below lca(x,y) on the y-side marks a prefix of y outside the path to x. -/
def MarkedTree.arc {V : Type} (T : MarkedTree V) (x y : V) : Prop :=
  x ≠ y ∧ ∃ p ∈ T.marks, p <+: T.path y ∧ ¬ p <+: T.path x

def Fitch {V : Type} (H : Digraph V) : Prop :=
  ∃ T : MarkedTree V, ∀ x y, H x y ↔ T.arc x y

def Tournament {V : Type} (G : Digraph V) : Prop :=
  (∀ x, ¬ G x x) ∧ ∀ x y, x ≠ y → (G x y ↔ ¬ G y x)

def Semicomplete {V : Type} (G : Digraph V) : Prop :=
  ∀ x y, x ≠ y → G x y ∨ G y x

def RankedOn {V : Type} (G : Digraph V) (S : V → Bool) : Prop :=
  ∃ r : V → Nat, ∀ x y, S x = true → S y = true → G x y → r x < r y

def selectedCount {n : Nat} (S : Fin n → Bool) : Nat := (List.finRange n).countP S

def TransitiveSubset {n : Nat} (G : Digraph (Fin n)) (k : Nat) : Prop :=
  ∃ S : Fin n → Bool, k ≤ selectedCount S ∧ RankedOn G S

def amplify {n M : Nat} (G : Digraph (Fin n)) : Digraph (Fin n ⊕ Fin M)
  | .inl x, .inl y => G x y
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr a, .inr b => a.val < b.val

def vertices (n M : Nat) : List (Fin n ⊕ Fin M) :=
  (List.finRange n).map Sum.inl ++ (List.finRange M).map Sum.inr

def sumOn {V : Type} : List V → (V → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + sumOn xs f

noncomputable def blockCost {V : Type} (rows cols : List V) (G H : Digraph V) : Nat := by
  classical
  exact sumOn rows (fun x => cols.countP (fun y => decide (H x y ∧ ¬ G x y)))

def Completion {n M : Nat} (G : Digraph (Fin n ⊕ Fin M)) (budget : Nat) : Prop :=
  ∃ H : Digraph (Fin n ⊕ Fin M), Fitch H ∧ (∀ x y, G x y → H x y) ∧
    blockCost (vertices n M) (vertices n M) G H ≤ budget
end FitchCompletion
