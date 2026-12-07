module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace FlexEndpoints
open scoped BigOperators

structure ParentTree (n : ℕ) where
  parent : Fin (n + 1) → Fin (n + 1)
  root : parent 0 = 0
  precedes : ∀ v, v ≠ 0 → parent v < v

structure Genotype (n : ℕ) where
  shared : Finset (Fin (n + 1))
  hetero : Finset (Fin (n + 1))
  disjoint : Disjoint shared hetero
  sharedRoot : 0 ∉ shared
  heteroRoot : 0 ∉ hetero

variable {n : ℕ}

def pathSites (T : ParentTree n) (v : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  ((Finset.range (n + 1)).image fun k => (T.parent^[k]) v).erase 0

noncomputable def lastShared (g : Genotype n) : Fin (n + 1) :=
  g.shared.sup id

noncomputable def lastActive (g : Genotype n) : Fin (n + 1) :=
  (g.shared ∪ g.hetero).sup id

def childCount (T : ParentTree n) (s : Finset (Fin (n + 1))) (v : Fin (n + 1)) : ℕ :=
  (s.filter fun i => T.parent i = v).card

def degree (T : ParentTree n) (g : Genotype n) (v : Fin (n + 1)) : ℕ :=
  (if v ∈ g.hetero then 1 else 0) + childCount T g.hetero v

def FeasibleRow (T : ParentTree n) (g : Genotype n) : Prop :=
  (∀ i ∈ g.shared, T.parent i ∈ insert 0 g.shared) ∧
  (∀ v, childCount T g.shared v ≤ 1) ∧
  (∀ i ∈ g.hetero, T.parent i ∈ insert (lastShared g) g.hetero) ∧
  (∀ v, degree T g v ≤ 2)

def Explains (T : ParentTree n) (g : Genotype n) (u v : Fin (n + 1)) : Prop :=
  pathSites T u ∩ pathSites T v = g.shared ∧
    (pathSites T u \ pathSites T v) ∪ (pathSites T v \ pathSites T u) = g.hetero

noncomputable def endVertices (T : ParentTree n) (g : Genotype n) : Finset (Fin (n + 1)) :=
  if g.hetero = ∅ then {lastShared g}
  else Finset.univ.filter fun v => degree T g v = 1

noncomputable def occupied {R : Type*} [Fintype R] (T : ParentTree n)
    (g : R → Genotype n) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.biUnion fun r => endVertices T (g r)

end FlexEndpoints
