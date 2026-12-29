module

public import TreeThresholds.CoverDefs

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft
open Finset Relation

variable {X V : Type*}

def Alone (r : V → Prop) := ∃ u, r u ∧ ∀ v, r v → v = u

def Couple (r : V → Prop) := ∃ u v, u ≠ v ∧ r u ∧ r v ∧ ∀ w, r w → w = u ∨ w = v

def Diagram.Binary (G : Diagram X V) : Prop :=
  G.Rooted ∧ ∀ v,
    (((¬ ∃ u, G.edge u v) ∨ Alone (fun u => G.edge u v)) ∧
      ((¬ ∃ w, G.edge v w) ∨ Couple (G.edge v))) ∨
    (Couple (fun u => G.edge u v) ∧ Alone (G.edge v))

def Diagram.IsTree (G : Diagram X V) : Prop :=
  G.Rooted ∧ ∀ u v w, G.edge u w → G.edge v w → u = v

universe u

def BinaryRealization {X : Type u} [DecidableEq X] (i : Input X) : Prop :=
  ∃ (V : Type u) (_ : Finite V) (G : Diagram X V), G.Binary ∧ G.Realizes i

def TreeRealization {X : Type u} [DecidableEq X] (i : Input X) : Prop :=
  ∃ (V : Type u) (_ : Finite V) (G : Diagram X V),
    G.IsTree ∧ G.NoUnary ∧ G.Realizes i

end TreeThresholdsDraft
