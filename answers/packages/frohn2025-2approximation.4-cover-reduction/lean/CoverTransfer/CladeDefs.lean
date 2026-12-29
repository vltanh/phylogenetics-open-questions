module

public import CoverTransfer.IndicatorDefs
public import Mathlib.Order.Lattice.Nat

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V J S : Type}

/-- Descendants of one terminal reticulation. Leaves carry the prescribed states. -/
inductive Clade (S : Type)
  | tip : S → Clade S
  | fork : Clade S → Clade S → Clade S

def observed : Clade S → Finset S
  | .tip s => {s}
  | .fork l r => observed l ∪ observed r

/-- Label both copies of a tree in the unfolding. Each leaf uses one copy. -/
inductive Descend : Clade S → S → S → ℕ → Prop
  | tip {s a b : S} : Descend (.tip s) a b (among a b s)
  | fork {l r : Clade S} {a b x y : S} {i j : ℕ}
      (left : Descend l x y i) (right : Descend r x y j) :
      Descend (.fork l r) a b (edit a x + edit b y + i + j)

def parentalCosts (T : Clade S) (a b : S) : Set ℕ :=
  {n | ∃ x y j, Descend T x y j ∧ edit a x + edit b y + j = n}

def price (T : Clade S) (a b : S) := sInf (parentalCosts T a b)

def smallBill (T : Clade S) (a b : Option S) :=
  if (observed T).card ≤ 2 then ∑ s ∈ observed T, baseClause a b s else 0

structure LowerTrees (V J S : Type) where
  upper : (V → S) → ℕ
  tree : J → Clade S
  first : J → V
  second : J → V

def parental [Fintype J] (G : LowerTrees V J S) (x : V → S) :=
  G.upper x + ∑ j, price (G.tree j) (x (G.first j)) (x (G.second j))

def simpleScore [Fintype J] (G : LowerTrees V J S) (x : V → S) (pick : J → Bool)
    (r d : J → S) :=
  G.upper x + ∑ j,
    (edit (x (if pick j then G.second j else G.first j)) (r j) + edit (r j) (d j))

def lightScore [Fintype J] (G : LowerTrees V J S) (x : V → S) :=
  G.upper x + ∑ j, smallBill (G.tree j) (some (x (G.first j))) (some (x (G.second j)))

def complexTrees [Fintype J] (G : LowerTrees V J S) :=
  univ.filter fun j => 2 < (observed (G.tree j)).card

def sameParents [Fintype J] (G : LowerTrees V J S) (x y : V → S) :=
  ∀ j ∈ complexTrees G, x (G.first j) = y (G.first j) ∧ x (G.second j) = y (G.second j)

def evidenceWeight {A : Type} [Fintype A] (W m : ℕ) (cost : A → ℕ) :=
  ∑ x, W ^ (m - cost x)

def ordinaryUpper [Fintype V] (N : DAG V Empty S) (G : LowerTrees V J S) :=
  ∀ x, G.upper x = ∑ v, edgeDiff N x v

def lightFormula [Fintype V] [Fintype S] [Fintype J] (N : DAG V Empty S)
    (G : LowerTrees V J S) (p : V → Option S) :=
  (∑ v, edgeClauses N p v none) +
  ∑ j, smallBill (G.tree j) (p (G.first j)) (p (G.second j))

def preserveLarge [Fintype J] (G : LowerTrees V J S) (x y : V → S) :=
  ∀ j ∈ complexTrees G,
    (x (G.first j) ∈ observed (G.tree j) → y (G.first j) = x (G.first j)) ∧
    (x (G.second j) ∈ observed (G.tree j) → y (G.second j) = x (G.second j))

def menuWeight [Fintype J] (G : LowerTrees V J S) :=
  ∏ j ∈ complexTrees G, ((observed (G.tree j)).card + 1)^2

end
end CoverTransfer
