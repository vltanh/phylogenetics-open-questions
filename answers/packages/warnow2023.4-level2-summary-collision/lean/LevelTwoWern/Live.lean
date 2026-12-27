module
public import LevelTwoWern.Scaffold
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Filter
open scoped Classical

def Takes (N : Network) (h : History) (x : ℕ) : Prop :=
  ∃ c ∈ N.contacts, Receives c h x

def Up (N : Network) (x y : ℕ) : Prop :=
  (y,x) ∈ N.genetic ∨ ((N.root,x) ∈ N.genetic ∧ (N.root,y) ∈ N.genetic ∧ x ≠ y)

def Active (N : Network) (h : History) (x y : ℕ) : Prop :=
  ∃ c ∈ N.contacts, IsContactArc c h x y ∨ IsContactArc c h y x

def Live (N : Network) (h : History) (x y : ℕ) : Prop :=
  Active N h x y ∨ (BackboneAdj N x y ∧
    ¬ (Up N x y ∧ Takes N h x) ∧ ¬ (Up N y x ∧ Takes N h y))

def OneCut (r : ℕ → ℕ → Prop) (f : ℕ → Bool) : Prop :=
  ∀ x y z w, r x y → r z w → f x ≠ f y → f z ≠ f w →
    (x = z ∧ y = w) ∨ (x = w ∧ y = z)

end LevelTwoWern
