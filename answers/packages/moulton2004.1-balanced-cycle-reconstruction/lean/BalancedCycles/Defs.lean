import Mathlib

/-! Concrete rooted binary trees and finite cycle covers.
The root carries a harmless stem weight: at total charge zero it contributes 1.
No assertion about optimal covers is included in these definitions. -/
namespace BalancedCycles

open scoped BigOperators

inductive Tree (α : Type*) where
  | tip (label : α) (weight : ℝ)
  | fork (left right : Tree α) (weight : ℝ)

def Tree.leaves {α : Type*} : Tree α → List α
  | .tip a _ => [a]
  | .fork l r _ => l.leaves ++ r.leaves

def Tree.edges {α : Type*} : Tree α → List (List α × ℝ)
  | .tip a w => [([a], w)]
  | .fork l r w => (l.leaves ++ r.leaves, w) :: (l.edges ++ r.edges)

def Tree.Good {α : Type*} (t : Tree α) : Prop := t.leaves.Nodup

def Tree.UnitWeights {α : Type*} (t : Tree α) : Prop :=
  ∀ e ∈ t.edges, 0 ≤ e.2 ∧ e.2 ≤ 1

def wordCharge {α G : Type*} [AddCommGroup G] (g : α → G) (w : List α) : G :=
  (w.map g).sum

def Tree.charge {α G : Type*} [AddCommGroup G] (g : α → G) (t : Tree α) : G :=
  wordCharge g t.leaves

abbrev Cover (α : Type*) := List (List α)

def Balanced {α G : Type*} [AddCommGroup G] (g : α → G) (C : Cover α) : Prop :=
  ∀ w ∈ C, wordCharge g w = 0

def Covers {α : Type*} (L : List α) (C : Cover α) : Prop := C.flatten.Perm L

def tourArcs {α : Type*} : List α → List (α × α)
  | [] => []
  | a :: l => (a :: l).zip (l ++ [a])

def coverArcs {α : Type*} (C : Cover α) : List (α × α) := C.flatMap tourArcs

def score {α : Type*} (p : α → α → ℝ) (C : Cover α) : ℝ :=
  ((coverArcs C).map fun a => p a.1 a.2).prod

def separates {α : Type*} [DecidableEq α] (A : List α) (x y : α) : Bool :=
  xor (decide (x ∈ A)) (decide (y ∈ A))

def pairCorr {α : Type*} [DecidableEq α] (E : List (List α × ℝ)) (x y : α) : ℝ :=
  (E.map fun e => if separates e.1 x y then e.2 else 1).prod

def flow {α G : Type*} [AddCommGroup G] [DecidableEq G]
    (g : α → G) (E : List (List α × ℝ)) : ℝ :=
  (E.map fun e => if wordCharge g e.1 = 0 then 1 else e.2).prod

def crossCount {α : Type*} [DecidableEq α] (A : List α) (C : Cover α) : ℕ :=
  (coverArcs C).countP fun a => separates A a.1 a.2

def close {α G : Type*} [AddCommGroup G] [DecidableEq G]
    (g : α → G) (C : Cover α) (O : List α) : Cover α × List α :=
  if wordCharge g O = 0 then (C ++ [O], []) else (C, O)

def route {α G : Type*} [AddCommGroup G] [DecidableEq G]
    (g : α → G) : Tree α → Cover α × List α
  | .tip a _ => close g [] [a]
  | .fork l r _ =>
      let L := route g l
      let R := route g r
      close g (L.1 ++ R.1) (L.2 ++ R.2)

end BalancedCycles
