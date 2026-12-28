module

public import TripartitionFibres.Model

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

variable {n : ℕ}

def Network.cover (G : Network n) (u v : G.Vertex) : Prop :=
  G.reaches u v ∧ u ≠ v ∧
    ∀ z, G.reaches u z → G.reaches z v → z = u ∨ z = v

def Network.bypass (G : Network n) (u v : G.Vertex) : Prop :=
  G.arc u v = true ∧ ¬ G.cover u v


def Network.senders (G : Network n) :=
  (@Finset.univ G.Vertex G.verticesFinite).filter (fun x => ∃ y, G.bypass x y)

def Network.compatible (G : Network n) (x y : G.Vertex) : Prop :=
  G.reaches x y ∧ x ≠ y ∧ ¬ G.cover x y ∧
  ∀ z, z ≠ y → (G.dominates z y ↔ (∀ u, G.cover u y → G.dominates z u) ∧ G.dominates z x)

def Network.accepts (G : Network n) (p : Equiv.Perm ↥G.senders) : Prop :=
  ∀ (x : ↥G.senders) y, G.bypass x.val y → G.compatible (p x).val y

def Network.matchings (G : Network n) :=
  univ.filter (G.accepts)

def Network.chosen (G : Network n) (p : Equiv.Perm ↥G.senders) (x y : G.Vertex) : Prop :=
  ∃ u : ↥G.senders, (p u).val = x ∧ G.bypass u.val y

abbrev Network.reroute (G : Network n) (p : Equiv.Perm ↥G.senders) : Network n where
  Vertex := G.Vertex
  verticesFinite := G.verticesFinite
  arc x y := decide (G.cover x y ∨ G.chosen p x y)
  root := G.root
  leaf := G.leaf

end TripartitionFibresChallenge
