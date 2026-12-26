module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Prod
public import Init.Data.List.Sublist

@[expose] public section

namespace GDLCount

abbrev Path := List Bool

inductive Tree where
  | leaf : Path → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq

namespace Tree

def size : Tree → ℕ
  | .leaf _ => 1
  | .fork l r => 1 + l.size + r.size

def internal : Tree → ℕ
  | .leaf _ => 0
  | .fork l r => 1 + l.internal + r.internal

/-- A mapping assigns a cell to every vertex, including the leaves. -/
@[reducible] def Assignment (C : Type*) : Tree → Type _
  | .leaf _ => C
  | .fork l r => C × Assignment C l × Assignment C r

noncomputable instance assignmentFintype {C : Type*} [Fintype C] (t : Tree) :
    Fintype (Assignment C t) := by
  induction t with
  | leaf x => exact inferInstanceAs (Fintype C)
  | fork l r il ir => exact inferInstanceAs (Fintype (C × Assignment C l × Assignment C r))

noncomputable instance assignmentDecidableEq {C : Type*} [DecidableEq C] (t : Tree) :
    DecidableEq (Assignment C t) := by
  induction t with
  | leaf x => exact inferInstanceAs (DecidableEq C)
  | fork l r il ir => exact inferInstanceAs (DecidableEq (C × Assignment C l × Assignment C r))

def root {C : Type*} : (t : Tree) → Assignment C t → C
  | .leaf _, a => a
  | .fork _ _, a => a.1

/-- All gene-parent/child constraints. -/
def Local {C : Type*} (allowed : Tree → C → Prop) (compatible : C → C → Prop) :
    (t : Tree) → Assignment C t → Prop
  | .leaf x, a => allowed (.leaf x) a
  | .fork l r, a => allowed (.fork l r) a.1 ∧
      compatible a.1 (root l a.2.1) ∧ compatible a.1 (root r a.2.2) ∧
      Local allowed compatible l a.2.1 ∧ Local allowed compatible r a.2.2

/-- The image of every vertex lies strictly below the supplied ancestral cell,
except that duplications may occupy the same species edge. -/
def Below {C : Type*} (compatible : C → C → Prop) (c : C) :
    (t : Tree) → Assignment C t → Prop
  | .leaf _, a => compatible c a
  | .fork l r, a => compatible c a.1 ∧ Below compatible c l a.2.1 ∧
      Below compatible c r a.2.2

/-- Doyon's ancestor constraint imposed on all strict gene-ancestor pairs. -/
def Global {C : Type*} (allowed : Tree → C → Prop) (compatible : C → C → Prop) :
    (t : Tree) → Assignment C t → Prop
  | .leaf x, a => allowed (.leaf x) a
  | .fork l r, a => allowed (.fork l r) a.1 ∧
      Below compatible a.1 l a.2.1 ∧ Below compatible a.1 r a.2.2 ∧
      Global allowed compatible l a.2.1 ∧ Global allowed compatible r a.2.2

/-- Multiplicative local vertex/edge weights. -/
def weight {C R : Type*} [CommSemiring R] (v : Tree → C → R) (e : C → C → R) :
    (t : Tree) → Assignment C t → R
  | .leaf x, a => v (.leaf x) a
  | .fork l r, a => v (.fork l r) a.1 *
      (e a.1 (root l a.2.1) * weight v e l a.2.1) *
      (e a.1 (root r a.2.2) * weight v e r a.2.2)

/-- The dynamic program, evaluated once per subtree and cell. -/
noncomputable def dp {C R : Type*} [Fintype C] [CommSemiring R]
    (allowed : Tree → C → Prop) (compatible : C → C → Prop)
    (v : Tree → C → R) (e : C → C → R) : Tree → C → R := by
  classical
  exact fun t => match t with
    | .leaf x => fun c => if allowed (.leaf x) c then v (.leaf x) c else 0
    | .fork l r => fun c => if allowed (.fork l r) c then
        v (.fork l r) c *
          (∑ d, if compatible c d then e c d * dp allowed compatible v e l d else 0) *
          (∑ d, if compatible c d then e c d * dp allowed compatible v e r d else 0)
      else 0

/-- Independent specification: sum over all vertex mappings, retaining exactly
those with the full ancestor condition and the prescribed root. -/
noncomputable def specification {C R : Type*} [Fintype C] [CommSemiring R]
    (allowed : Tree → C → Prop) (compatible : C → C → Prop)
    (v : Tree → C → R) (e : C → C → R) (t : Tree) (c : C) : R := by
  classical
  exact ∑ a : Assignment C t,
    if Global allowed compatible t a ∧ root t a = c then weight v e t a else 0

end Tree

structure Cell where
  path : Path
  edge : Bool
  deriving DecidableEq

/-- A species edge is named by its lower endpoint. -/
def compatible (c d : Cell) : Prop :=
  c.path <+: d.path ∧ (c.path ≠ d.path ∨ c.edge = true)

/-- Species vertices strictly between two cells. -/
def between (c d : Cell) (p : Path) : Prop :=
  c.path <+: p ∧ (c.path ≠ p ∨ c.edge = true) ∧ p <+: d.path ∧ p ≠ d.path

/-- Losses count actual intervening species vertices, not a supplied cost oracle. -/
noncomputable def losses (vertices : Finset Path) (c d : Cell) : ℕ := by
  classical
  exact (vertices.filter fun p => between c d p).card

/-- All leaf labels descend from a specified species vertex. -/
def commonAncestor (p : Path) : Tree → Prop
  | .leaf x => p <+: x
  | .fork l r => commonAncestor p l ∧ commonAncestor p r

/-- The LCA is specified by its universal property, not assumed as an oracle. -/
def isLCA (p : Path) (t : Tree) : Prop :=
  commonAncestor p t ∧ ∀ q, commonAncestor q t → q <+: p

/-- A finite species topology is a prefix-closed set of vertex addresses.
The root has address []; vertices have either zero or two children. -/
structure SpeciesTree where
  vertices : Finset Path
  root_mem : [] ∈ vertices
  prefix_closed : ∀ {p q}, p <+: q → q ∈ vertices → p ∈ vertices
  binary : ∀ p, (p ++ [false] ∈ vertices) ↔ (p ++ [true] ∈ vertices)

namespace SpeciesTree

def IsLeaf (s : SpeciesTree) (p : Path) : Prop :=
  p ∈ s.vertices ∧ p ++ [false] ∉ s.vertices ∧ p ++ [true] ∉ s.vertices

def cells (s : SpeciesTree) : Finset Cell :=
  s.vertices.image (fun p => ⟨p, false⟩) ∪
    (s.vertices.erase []).image (fun p => ⟨p, true⟩)

abbrev State (s : SpeciesTree) := {c : Cell // c ∈ s.cells}

instance (s : SpeciesTree) : Fintype s.State := inferInstanceAs (Fintype {c // c ∈ s.cells})
instance (s : SpeciesTree) : DecidableEq s.State := inferInstance

/-- Exactly the base and tree-mapping constraints of Doyon et al. (2009).
The root is pinned separately to its LCA when querying the DP. -/
def allowed (s : SpeciesTree) : Tree → s.State → Prop
  | .leaf x, c => c.val = ⟨x, false⟩ ∧ s.IsLeaf x
  | .fork l r, c => if c.val.edge then commonAncestor c.val.path (.fork l r)
      else isLCA c.val.path (.fork l r)

def vertexCost {s : SpeciesTree} (dupWeight : ℕ) (_ : Tree) (c : s.State) : ℕ :=
  if c.val.edge then dupWeight else 0

noncomputable def edgeCost (s : SpeciesTree) (lossWeight : ℕ) (c d : s.State) : ℕ :=
  lossWeight * losses s.vertices c.val d.val

end SpeciesTree
end GDLCount
