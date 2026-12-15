module
public import LevelTwoWern.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Filter
open scoped Classical

/-- Suppressing the root preserves distinct edges. -/
def SimpleSuppression (N : Network) : Prop :=
  ∀ e ∈ N.contacts, ¬ ((N.root,e.1) ∈ N.genetic ∧ (N.root,e.2) ∈ N.genetic)

/-- Adjacency in the genetic tree with its root suppressed. -/
def BackboneAdj (N : Network) (x y : ℕ) : Prop :=
  x ∈ N.vertices.erase N.root ∧ y ∈ N.vertices.erase N.root ∧ x ≠ y ∧
    ((x,y) ∈ N.genetic ∨ (y,x) ∈ N.genetic ∨
      ((N.root,x) ∈ N.genetic ∧ (N.root,y) ∈ N.genetic))

def ContactAdj (N : Network) (x y : ℕ) : Prop :=
  (x,y) ∈ N.contacts ∨ (y,x) ∈ N.contacts

def Branches (N : Network) : Finset ℕ :=
  (N.vertices.erase N.root \ N.leaves).filter (fun x => Outdegree N x = 2)

def Within (B : Finset ℕ) (r : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  x ∈ B ∧ y ∈ B ∧ r x y

def Edges (N : Network) (B : Finset ℕ) : Finset Arc :=
  (B ×ˢ B).filter (fun e => e.1 < e.2 ∧ UAdj N e.1 e.2)

def TreeEdges (N : Network) (B : Finset ℕ) : Finset Arc :=
  (B ×ˢ B).filter (fun e => e.1 < e.2 ∧ BackboneAdj N e.1 e.2)

def LinkEdges (N : Network) (B : Finset ℕ) : Finset Arc :=
  (B ×ˢ B).filter (fun e => e.1 < e.2 ∧ ContactAdj N e.1 e.2)

end LevelTwoWern
