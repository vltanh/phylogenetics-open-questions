module

public import SimpleTriplets.Defs
import all SimpleTriplets.Defs

@[expose] public section

namespace SimpleTriplets.Network
open Finset

def adj (N : Network) (u v : ℕ) : Prop := (u,v) ∈ N.arcs ∨ (v,u) ∈ N.arcs

def crosses (S : Taxa) (e : ℕ × ℕ) : Prop :=
  e.1 ∈ S ∧ e.2 ∉ S ∨ e.2 ∈ S ∧ e.1 ∉ S

instance (S : Taxa) (e : ℕ × ℕ) : Decidable (crosses S e) := by
  unfold crosses
  infer_instance

def rim (N : Network) (S : Taxa) : Arcs := N.arcs.filter (crosses S)

def between (N : Network) (A B : Taxa) : Arcs :=
  N.arcs.filter fun e => (e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.2 ∈ A ∧ e.1 ∈ B)

def whole (N : Network) (S : Taxa) : Prop :=
  ∀ U ⊆ N.vertices, 3 ≤ U.card → N.support U → ∀ x ∈ U, x ∈ S → U ⊆ S

def internalSide (N : Network) (X S : Taxa) : Prop :=
  S ⊆ N.vertices ∧ Disjoint S (X.image N.leaf) ∧ (∃ x ∈ S, x ≠ N.root) ∧
  N.whole S ∧ (N.rim S).card ≤ 2

def below (N : Network) (X S : Taxa) : Taxa := X.filter fun x => N.leaf x ∈ S

end SimpleTriplets.Network
