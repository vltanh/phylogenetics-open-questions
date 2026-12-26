module

public import Mathlib

@[expose] public section

open Finset Relation

namespace TrinetDecomposition

variable {L : Type} [DecidableEq L] {Shape V : Type}

abbrev PairRule (L : Type) := L → L → L → Bool

def Closed (leaves : Finset L) (rule : PairRule L) (cluster : Finset L) : Prop :=
  cluster ⊆ leaves ∧ ∀ x ∈ cluster, ∀ y ∈ cluster, x ≠ y →
    ∀ z ∈ leaves, rule x y z = true → z ∈ cluster

def advance (leaves : Finset L) (rule : PairRule L) (cluster : Finset L) : Finset L :=
  cluster ∪ leaves.filter fun z => ∃ x ∈ cluster, ∃ y ∈ cluster,
    x ≠ y ∧ rule x y z = true

def iterateRules (leaves : Finset L) (rule : PairRule L) (seed : Finset L) : ℕ → Finset L
  | 0 => seed
  | k + 1 => advance leaves rule (iterateRules leaves rule seed k)

def pairClosure (leaves : Finset L) (rule : PairRule L) (x y : L) : Finset L :=
  iterateRules leaves rule {x, y} leaves.card

def stripSuffix (trace : List Shape) (count : ℕ) : List Shape :=
  trace.take (trace.length - count)

/-- The arcs lying on a directed walk from an entry to a selected terminal. -/
def pathHull (edge : V → V → Prop) (entry : V) (selected : Set V) : V → V → Prop :=
  fun u v => edge u v ∧ ReflTransGen edge entry u ∧ ∃ x ∈ selected, ReflTransGen edge v x

end TrinetDecomposition
