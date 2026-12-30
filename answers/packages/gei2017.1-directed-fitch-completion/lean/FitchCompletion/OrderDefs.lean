module

public import FitchCompletion.DeletionDefs

@[expose] public section

namespace FitchCompletion

variable {n : ℕ} {V : Type}

/-- Length of each undirected edge, charged once in label order. -/
def wire (G : Matrix n) (p : Layout n) (i j : Fin n) : ℕ :=
  if i < j ∧ G i j then
    max (p i).val (p j).val - min (p i).val (p j).val
  else 0

def linearArrangement (G : Matrix n) (k : ℕ) :=
  ∃ p : Layout n, ∑ i, ∑ j, wire G p i j ≤ k

def nonarcPath (G : Digraph V) : Digraph V := Relation.ReflTransGen (fun x y => ¬ G x y)

def closedGraph (G : Digraph V) : Digraph V := fun x y => ¬ nonarcPath G x y

def Comparable (G : Digraph V) := ∀ x y, nonarcPath G x y ∨ nonarcPath G y x

def Oriented (G : Digraph V) := ∀ x y, G x y → ¬G y x

end FitchCompletion
