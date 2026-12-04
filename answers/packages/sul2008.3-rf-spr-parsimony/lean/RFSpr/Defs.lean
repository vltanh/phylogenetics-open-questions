import Mathlib

open scoped BigOperators

noncomputable section

namespace RFSpr

def halfRF {σ : Type} [DecidableEq σ] (A B : Finset σ) : ℕ :=
  ((A \ B).card + (B \ A).card) / 2

def guideDistance {σ : Type} [DecidableEq σ] (A R : Finset σ) (rank : ℕ) : ℤ :=
  (rank : ℤ) - ((A ∩ R).card : ℤ)

def minCost {α : Type} (p : α → Prop) (cost : α → ℕ) : ℕ :=
  sInf {n | ∃ a, p a ∧ cost a = n}

abbrev Node (n : ℕ) := Fin (2*n-2)
abbrev Edge (n : ℕ) := Fin (2*n-3)
abbrev LeafSet (n : ℕ) := Finset (Fin n)

structure BinaryTree (n : ℕ) where
  endpoint : Edge n → Node n × Node n
  leaf : Fin n → Node n
  graph : SimpleGraph (Node n)
  isTree : graph.IsTree
  joins : ∀ u v, graph.Adj u v ↔ ∃ e, endpoint e = (u,v) ∨ endpoint e = (v,u)
  noLoops : ∀ e, (endpoint e).1 ≠ (endpoint e).2
  edgeOnce : ∀ e f, endpoint e = endpoint f ∨ endpoint e = Prod.swap (endpoint f) → e = f
  leafInjective : Function.Injective leaf
  degrees : ∀ v,
    (Finset.univ.filter (fun e => (endpoint e).1 = v ∨ (endpoint e).2 = v)).card =
      if v ∈ Finset.univ.image leaf then 1 else 3

def edgeSeparates {n : ℕ} (T : BinaryTree n) (e : Edge n) (S : LeafSet n) : Prop :=
  ∃ z : Node n → Bool, (∀ i, z (T.leaf i) = true ↔ i ∈ S) ∧
    ∀ f, z (T.endpoint f).1 ≠ z (T.endpoint f).2 ↔ f = e

def displayedSides {n : ℕ} (T : BinaryTree n) : Finset (LeafSet n) := by
  classical
  exact Finset.univ.filter fun S => ∃ e, edgeSeparates T e S

def internalSplits {n : ℕ} (T : BinaryTree n) : Finset (LeafSet n) :=
  (displayedSides T).filter
    fun S => 2 ≤ S.card ∧ S.card+2 ≤ n ∧ (∀ i ∈ S, i.val ≠ 0)

def reducedSplits {n : ℕ} (T : BinaryTree n) (x : Fin n) : Finset (LeafSet n) :=
  ((displayedSides T).image fun S => S.erase x).filter
    fun S => 2 ≤ S.card ∧ S.card+2 ≤ n-1

def leafSPR {n : ℕ} (T U : BinaryTree n) : Prop :=
  internalSplits T ≠ internalSplits U ∧ ∃ x, reducedSplits T x = reducedSplits U x

def binaryParsimony {n : ℕ} (T : BinaryTree n) (S : LeafSet n) : ℕ :=
  minCost (fun z : Node n → Bool => ∀ i, z (T.leaf i) = true ↔ i ∈ S)
    fun z => (Finset.univ.filter fun e => z (T.endpoint e).1 ≠ z (T.endpoint e).2).card

def weightedParsimony {n : ℕ} (T : BinaryTree n) (D : Finset (LeafSet n))
    (weight : LeafSet n → ℕ) : ℕ :=
  ∑ S ∈ D, weight S * binaryParsimony T S

def shellMinimum (K n r : ℕ) : ℕ :=
  if r = 0 then K+5 else if r = n-3 then K+4 else K+6

end RFSpr
