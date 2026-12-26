module

public import Mathlib

@[expose] public noncomputable section

namespace SparseSplits

open Finset
open scoped Classical

abbrev Vtx (n r : ℕ) := Fin (2*n + 2*r - 1)
abbrev Split (n : ℕ) := Fin n → Bool
abbrev Call (n : ℕ) := Fin n → Option Bool
abbrev Alignment (n m : ℕ) := Fin m → Call n

structure Graph (n r : ℕ) where
  root : Vtx n r
  leaf : Fin n ↪ Vtx n r
  hybrid : Fin r ↪ Vtx n r
  arcs : Finset (Vtx n r × Vtx n r)
  deriving DecidableEq

variable {n r : ℕ}

def Graph.arc (N : Graph n r) (u v : Vtx n r) : Prop := (u,v) ∈ N.arcs

def Graph.indeg (N : Graph n r) (v : Vtx n r) : ℕ :=
  (univ.filter fun u => N.arc u v).card

def Graph.outdeg (N : Graph n r) (v : Vtx n r) : ℕ :=
  (univ.filter fun u => N.arc v u).card

def Graph.cycle (N : Graph n r) (S : Finset (Vtx n r)) : Prop :=
  ∃ k : ℕ, ∃ f : Fin k ↪ Vtx n r, 3 ≤ k ∧ univ.image f = S ∧
    ∀ i j : Fin k, j.val = (i.val + 1) % k → N.arc (f i) (f j) ∨ N.arc (f j) (f i)

def Graph.binary (N : Graph n r) : Prop :=
  N.indeg N.root = 0 ∧ N.outdeg N.root = 2 ∧
  (∀ i, N.indeg (N.leaf i) = 1 ∧ N.outdeg (N.leaf i) = 0) ∧
  (∀ i, N.indeg (N.hybrid i) = 2 ∧ N.outdeg (N.hybrid i) = 1) ∧
  (∀ v, v ≠ N.root → (∀ i, N.leaf i ≠ v) → (∀ i, N.hybrid i ≠ v) →
     N.indeg v = 1 ∧ N.outdeg v = 2) ∧
  ∃ rank : Vtx n r → ℕ, ∀ u v, N.arc u v → rank u < rank v

/-- The length cutoff counts the vertices remaining after suppressing the root. -/
structure Graph.Valid (N : Graph n r) (g : ℕ) : Prop where
  shape : N.binary
  separate : ∀ S T, N.cycle S → N.cycle T → S ≠ T → Disjoint S T
  length : ∀ S, N.cycle S → g ≤ (S.erase N.root).card
  gall : ∀ i, ∃ S, N.cycle S ∧ N.hybrid i ∈ S ∧
    (∀ j, N.hybrid j ∈ S → j = i) ∧ ∀ j, N.leaf j ∉ S

/-- A switching keeps exactly the specified parent at each nonroot vertex. -/
def Graph.pick (N : Graph n r) (P : Vtx n r → Vtx n r) : Prop :=
  ∀ v, v ≠ N.root → N.arc (P v) v

def Graph.edge (N : Graph n r) (P : Vtx n r → Vtx n r) (u v : Vtx n r) : Prop :=
  v ≠ N.root ∧ P v = u

def Graph.below (N : Graph n r) (P : Vtx n r → Vtx n r) (v w : Vtx n r) : Prop :=
  Relation.ReflTransGen (N.edge P) v w

def Graph.displays (N : Graph n r) (s : Split n) : Prop :=
  (∃ i j, s i ≠ s j) ∧ ∃ P, N.pick P ∧ ∃ v, v ≠ N.root ∧
    ∃ b : Bool, ∀ i, s i = b ↔ N.below P v (N.leaf i)

def Graph.oneChange (N : Graph n r) (s : Split n) : Prop :=
  (∃ i j, s i ≠ s j) ∧ ∃ P, N.pick P ∧ ∃ v, v ≠ N.root ∧
    ∃ state : Vtx n r → Bool, (∀ i, state (N.leaf i) = s i) ∧
      ∀ u, u ≠ N.root → (state (P u) ≠ state u ↔ u = v)

end SparseSplits
