import Mathlib

open scoped BigOperators

namespace BinaryBudgets

abbrev Data (n m : ℕ) := Fin n → Fin m → Bool

structure TaxonTree (n vertices : ℕ) where
  graph : SimpleGraph (Fin vertices)
  tree : graph.IsTree
  leaf : Fin n → Fin vertices
  injective : Function.Injective leaf
  degree_one : ∀ x, ∃! y, graph.Adj (leaf x) y

def sameRegion {v : ℕ} (g : SimpleGraph (Fin v)) (value : Fin v → Bool)
    (state : Bool) (a b : Fin v) : Prop :=
  value a = state ∧ value b = state ∧
    Relation.ReflTransGen (fun x y => g.Adj x y ∧ value x = state ∧ value y = state) a b

def stateBudget {v : ℕ} (g : SimpleGraph (Fin v)) (value : Fin v → Bool)
    (state : Bool) (bound : ℕ) : Prop :=
  ∃ representatives : Finset (Fin v), representatives.card ≤ bound ∧
    ∀ x, value x = state → ∃ y ∈ representatives, sameRegion g value state x y

def fits {n m v : ℕ} (tree : TaxonTree n v) (data : Data n m)
    (labels : Fin v → Fin m → Bool) (zero one : Fin m → ℕ) : Prop :=
  (∀ x j, labels (tree.leaf x) j = data x j) ∧
    (∀ j, stateBudget tree.graph (fun x => labels x j) false (zero j) ∧
      stateBudget tree.graph (fun x => labels x j) true (one j))

def rootedSteps {v : ℕ} (g : SimpleGraph (Fin v)) (root : Fin v)
    (state : Fin v → Bool) («from» «to» : Bool) (x y : Fin v) : Prop :=
  g.Adj x y ∧ g.dist root x < g.dist root y ∧ state x = «from» ∧ state y = «to»

def atMostOnce {v : ℕ} (change : Fin v → Fin v → Prop) : Prop :=
  ∀ x y a b, change x y → change a b → x = a ∧ y = b

def persistent {n m : ℕ} (data : Data n m) : Prop :=
  ∃ v, ∃ tree : TaxonTree n v, ∃ labels : Fin v → Fin m → Bool, ∃ root : Fin v,
    (∀ j, labels root j = false) ∧ (∀ x j, labels (tree.leaf x) j = data x j) ∧
    ∀ j, atMostOnce (rootedSteps tree.graph root (fun x => labels x j) false true) ∧
      atMostOnce (rootedSteps tree.graph root (fun x => labels x j) true false)

def pairsOnFour : Data 4 6 :=
  fun x j => !(if j.val = 0 then x.val == 0 || x.val == 1
    else if j.val = 1 then x.val == 0 || x.val == 2
    else if j.val = 2 then x.val == 0 || x.val == 3
    else if j.val = 3 then x.val == 1 || x.val == 2
    else if j.val = 4 then x.val == 1 || x.val == 3
    else x.val == 2 || x.val == 3)

def splitCompatible {α : Type} (x y : α → Bool) : Prop :=
  ∃ a b : Bool, ∀ t, ¬ (x t = a ∧ y t = b)

def oneCrossing {v : ℕ} (g : SimpleGraph (Fin v)) (side : Fin v → Bool) : Prop :=
  ∃ a b, g.Adj a b ∧ side a ≠ side b ∧
    ∀ x y, g.Adj x y → side x ≠ side y → (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def commonRefinementData {n m q : ℕ} (data : Data n m) (exceptional : Finset (Fin m))
    (g : SimpleGraph (Fin q)) (labels : Fin q → Fin m → Bool) (assign : Fin n → Fin q) : Prop :=
  (∀ x j, j ∈ exceptional → labels (assign x) j = data x j) ∧
  (∀ j l, j ∉ exceptional → l ∉ exceptional →
    splitCompatible (fun x => data x j) (fun x => data x l)) ∧
  (∀ j side, j ∉ exceptional → oneCrossing g side →
    splitCompatible (fun x => data x j) (fun x => side (assign x)))

def quotientBound {m : ℕ} (exceptional : Finset (Fin m)) (zero one : Fin m → ℕ) : ℕ :=
  1 + ∑ j ∈ exceptional, (zero j + one j - 1)

end BinaryBudgets
