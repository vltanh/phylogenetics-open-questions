module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Prod
public import Init.Data.List.Sublist
public import Mathlib.Algebra.Polynomial.Coeff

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

namespace GDLCount.Tree

variable {C : Type*}

/-- Total additive vertex and edge cost of a vertex mapping. -/
def cost (v : Tree → C → ℕ) (e : C → C → ℕ) :
    (t : Tree) → Assignment C t → ℕ
  | .leaf x, a => v (.leaf x) a
  | .fork l r, a => v (.fork l r) a.1 +
      (e a.1 (root l a.2.1) + cost v e l a.2.1) +
      (e a.1 (root r a.2.2) + cost v e r a.2.2)


end GDLCount.Tree

namespace GDLCount.SpeciesTree

noncomputable def histogram (s : SpeciesTree) (D L : ℕ) (t : Tree) (c : s.State) : Polynomial ℕ :=
  Tree.dp s.allowed (fun c d => compatible c.val d.val)
    (fun t c => Polynomial.X ^ vertexCost D t c)
    (fun c d => Polynomial.X ^ s.edgeCost L c d) t c

noncomputable def numberAtCost (s : SpeciesTree) (D L : ℕ)
    (t : Tree) (c : s.State) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun a : Tree.Assignment s.State t =>
    Tree.Global s.allowed (fun c d => compatible c.val d.val) t a ∧
    Tree.root t a = c ∧ Tree.cost (vertexCost D) (s.edgeCost L) t a = k).card

end GDLCount.SpeciesTree

namespace GDLCount.SpeciesTree

noncomputable def duplicationCount (s : SpeciesTree) (t : Tree)
    (a : Tree.Assignment s.State t) : ℕ :=
  Tree.cost (vertexCost 1) (s.edgeCost 0) t a

noncomputable def lossCount (s : SpeciesTree) (t : Tree)
    (a : Tree.Assignment s.State t) : ℕ :=
  Tree.cost (vertexCost 0) (s.edgeCost 1) t a

def jointRadix (s : SpeciesTree) (t : Tree) : ℕ :=
  t.internal * (2 * s.vertices.card) + 1

noncomputable def numberAtEvents (s : SpeciesTree) (t : Tree)
    (c : s.State) (d l : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun a : Tree.Assignment s.State t =>
    Tree.Global s.allowed (fun c d => compatible c.val d.val) t a ∧
    Tree.root t a = c ∧ s.duplicationCount t a = d ∧ s.lossCount t a = l).card

end GDLCount.SpeciesTree

namespace GDLCountChallenge

open GDLCount

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Exact global-reconciliation count at every duplication/loss cost. -/
theorem histogram_coeff (s : SpeciesTree) (D L : ℕ)
    (t : Tree) (c : s.State) (k : ℕ) :
    (s.histogram D L t c).coeff k = s.numberAtCost D L t c k := by
  sorry

/-- A uniform input-size bound for every valid reconciliation. -/
theorem reconciliation_cost_bound (s : SpeciesTree) (D L : ℕ)
    (t : Tree) (a : Tree.Assignment s.State t)
    (ha : Tree.Global s.allowed (fun c d => compatible c.val d.val) t a) :
    Tree.cost (SpeciesTree.vertexCost D) (s.edgeCost L) t a ≤
      t.internal * (D + 2 * (L * s.vertices.card)) := by
  sorry

/-- The histogram has no coefficients beyond the degree bound. -/
theorem histogram_coeff_eq_zero (s : SpeciesTree) (D L : ℕ)
    (t : Tree) (c : s.State) (k : ℕ)
    (hk : t.internal * (D + 2 * (L * s.vertices.card)) < k) :
    (s.histogram D L t c).coeff k = 0 := by
  sorry

/-- The cumulative coefficients count all maps within an actual cost budget. -/
theorem histogram_budget (s : SpeciesTree) (D L : ℕ)
    (t : Tree) (c : s.State) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (s.histogram D L t c).coeff k) =
      (Finset.univ.filter fun a : Tree.Assignment s.State t =>
        Tree.Global s.allowed (fun c d => compatible c.val d.val) t a ∧
        Tree.root t a = c ∧
        Tree.cost (SpeciesTree.vertexCost D) (s.edgeCost L) t a ≤ K).card := by
  sorry

/-- One encoded histogram recovers the complete joint duplication/loss profile. -/
theorem joint_count (s : SpeciesTree) (t : Tree)
    (c : s.State) (d l : ℕ) :
    s.numberAtEvents t c d l =
      if l < s.jointRadix t then
        (s.histogram (s.jointRadix t) 1 t c).coeff (s.jointRadix t * d + l)
      else 0 := by
  sorry

end GDLCountChallenge
