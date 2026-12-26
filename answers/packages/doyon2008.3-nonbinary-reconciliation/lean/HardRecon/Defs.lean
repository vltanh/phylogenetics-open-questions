import Mathlib

/-!
Pure definitions. All species cells are concrete prefix addresses. Duplications
are binary. A nonbinary gene vertex can only represent a hard speciation.
No result proofs are imported by the independent Palomar Challenge.
-/

namespace HardRecon

abbrev Path := List ℕ

structure Cell where
  path : Path
  edge : Bool
  deriving DecidableEq

/-- The incoming edge is before its lower endpoint. -/
def Cell.rank (c : Cell) : ℕ := 2 * c.path.length + if c.edge then 0 else 1

/-- Equality is permitted only for two events on the same species edge. -/
def compatible (c d : Cell) : Prop :=
  c.path <+: d.path ∧ (c.path ≠ d.path ∨ c.edge = true)

def between (c d : Cell) (p : Path) : Prop :=
  c.path <+: p ∧ (c.path ≠ p ∨ c.edge = true) ∧ p <+: d.path ∧ p ≠ d.path

instance (c d : Cell) : DecidablePred (between c d) := fun p => by
  unfold between
  infer_instance

structure SpeciesTree where
  vertices : Finset Path
  root_mem : [] ∈ vertices
  prefix_closed : ∀ {p q}, p <+: q → q ∈ vertices → p ∈ vertices

namespace SpeciesTree

def children (s : SpeciesTree) (p : Path) : Finset Path :=
  s.vertices.filter fun q => p <+: q ∧ q.length = p.length + 1

def IsLeaf (s : SpeciesTree) (p : Path) : Prop :=
  p ∈ s.vertices ∧ s.children p = ∅

/-- No stem edge by default; enabling `stem` adds exactly one ancestral cell. -/
def cells (s : SpeciesTree) (stem : Bool) : Finset Cell :=
  s.vertices.image (fun p => ⟨p, false⟩) ∪
    (if stem then s.vertices else s.vertices.erase []).image (fun p => ⟨p, true⟩)

abbrev State (s : SpeciesTree) (stem : Bool) := {c : Cell // c ∈ s.cells stem}

instance (s : SpeciesTree) (stem : Bool) : Fintype (s.State stem) :=
  inferInstanceAs (Fintype {c // c ∈ s.cells stem})

instance (s : SpeciesTree) (stem : Bool) : DecidableEq (s.State stem) := inferInstance

def hard (s : SpeciesTree) : Prop :=
  ∀ p ∈ s.vertices, (s.children p).card ≠ 1

def edgeLoss (s : SpeciesTree) (c d : Cell) : ℕ :=
  ∑ p ∈ s.vertices.filter (between c d), ((s.children p).card - 1)

end SpeciesTree

inductive Tree where
  | leaf : Path → Tree
  | node (n : ℕ) (child : Fin (n + 2) → Tree) : Tree

namespace Tree

noncomputable local instance propDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def size : Tree → ℕ
  | .leaf _ => 1
  | .node _ f => 1 + ∑ i, size (f i)

def commonAncestor (p : Path) : Tree → Prop
  | .leaf x => p <+: x
  | .node _ f => ∀ i, commonAncestor p (f i)

def isLCA (p : Path) (t : Tree) : Prop :=
  commonAncestor p t ∧ ∀ q, commonAncestor q t → q <+: p

/-- Each child must occupy its own daughter species cone. The witnesses are
forced by the nonempty descendant label sets, rather than counted as outputs. -/
def separated (s : SpeciesTree) (p : Path) {n : ℕ}
    (f : Fin (n + 2) → Tree) : Prop :=
  ∃ b : Fin (n + 2) → Path, Function.Injective b ∧
    ∀ i, b i ∈ s.children p ∧ commonAncestor (b i) (f i)

/-- Actual event conditions, including binary duplication semantics. -/
def allowed (s : SpeciesTree) {stem : Bool} : Tree → s.State stem → Prop
  | .leaf x, c => c.val = ⟨x, false⟩ ∧ s.IsLeaf x
  | .node n f, c => if c.val.edge then
      n = 0 ∧ commonAncestor c.val.path (.node n f)
    else isLCA c.val.path (.node n f) ∧ separated s c.val.path f

/-- One species cell for every actual gene vertex. -/
@[reducible] def Assignment (C : Type*) : Tree → Type _
  | .leaf _ => C
  | .node n f => C × ((i : Fin (n + 2)) → Assignment C (f i))

noncomputable instance assignmentFintype {C : Type*} [Fintype C] (t : Tree) :
    Fintype (Assignment C t) := by
  induction t with
  | leaf x => exact inferInstanceAs (Fintype C)
  | node n f ih =>
      letI (i : Fin (n + 2)) : Fintype (Assignment C (f i)) := ih i
      exact inferInstanceAs (Fintype (C × ((i : Fin (n + 2)) → Assignment C (f i))))

noncomputable instance assignmentDecidableEq {C : Type*} (t : Tree) :
    DecidableEq (Assignment C t) := Classical.decEq _

def root {C : Type*} : (t : Tree) → Assignment C t → C
  | .leaf _, a => a
  | .node _ _, a => a.1

def merge {C : Type*} (choose : C → C → C) :
    (t : Tree) → Assignment C t → Assignment C t → Assignment C t
  | .leaf _, a, b => choose a b
  | .node _ f, a, b => (choose a.1 b.1, fun i => merge choose (f i) (a.2 i) (b.2 i))

def assignmentDistance {C : Type*} (height : C → ℕ) :
    (t : Tree) → Assignment C t → Assignment C t → ℕ
  | .leaf _, a, b => max (height a) (height b) - min (height a) (height b)
  | .node _ f, a, b => (max (height a.1) (height b.1) - min (height a.1) (height b.1)) +
      ∑ i, assignmentDistance height (f i) (a.2 i) (b.2 i)

def Local {C : Type*} (allow : Tree → C → Prop) (rel : C → C → Prop) :
    (t : Tree) → Assignment C t → Prop
  | .leaf x, a => allow (.leaf x) a
  | .node n f, a => allow (.node n f) a.1 ∧
      ∀ i, rel a.1 (root (f i) (a.2 i)) ∧ Local allow rel (f i) (a.2 i)

def Below {C : Type*} (rel : C → C → Prop) (c : C) :
    (t : Tree) → Assignment C t → Prop
  | .leaf _, a => rel c a
  | .node _ f, a => rel c a.1 ∧ ∀ i, Below rel c (f i) (a.2 i)

/-- The independent specification imposes ancestry on every strict ancestor
pair, not just the gene-tree edges used by the dynamic program. -/
def Global {C : Type*} (allow : Tree → C → Prop) (rel : C → C → Prop) :
    (t : Tree) → Assignment C t → Prop
  | .leaf x, a => allow (.leaf x) a
  | .node n f, a => allow (.node n f) a.1 ∧
      (∀ i, Below rel a.1 (f i) (a.2 i)) ∧
      ∀ i, Global allow rel (f i) (a.2 i)

def weight {C R : Type*} [CommSemiring R]
    (v : Tree → C → R) (e : C → C → R) : (t : Tree) → Assignment C t → R
  | .leaf x, a => v (.leaf x) a
  | .node n f, a => v (.node n f) a.1 *
      ∏ i, (e a.1 (root (f i) (a.2 i)) * weight v e (f i) (a.2 i))

def cost {C : Type*} (v : Tree → C → ℕ) (e : C → C → ℕ) :
    (t : Tree) → Assignment C t → ℕ
  | .leaf x, a => v (.leaf x) a
  | .node n f, a => v (.node n f) a.1 +
      ∑ i, (e a.1 (root (f i) (a.2 i)) + cost v e (f i) (a.2 i))

noncomputable def dp {C R : Type*} [Fintype C] [CommSemiring R]
    (allow : Tree → C → Prop) (rel : C → C → Prop)
    (v : Tree → C → R) (e : C → C → R) : Tree → C → R
  | .leaf x, c => if allow (.leaf x) c then v (.leaf x) c else 0
  | .node n f, c => if allow (.node n f) c then
      v (.node n f) c * ∏ i,
        ∑ d, if rel c d then e c d * dp allow rel v e (f i) d else 0
    else 0

noncomputable def specification {C R : Type*} [Fintype C] [CommSemiring R]
    (allow : Tree → C → Prop) (rel : C → C → Prop)
    (v : Tree → C → R) (e : C → C → R) (t : Tree) (c : C) : R := by
  classical
  exact ∑ a : Assignment C t,
    if Global allow rel t a ∧ root t a = c then weight v e t a else 0

def vertexDup {s : SpeciesTree} {stem : Bool} (_ : Tree) (c : s.State stem) : ℕ :=
  if c.val.edge then 1 else 0

def vertexLoss (s : SpeciesTree) {stem : Bool} : Tree → s.State stem → ℕ
  | .leaf _, _ => 0
  | .node n _, c => if c.val.edge then 0 else (s.children c.val.path).card - (n + 2)

abbrev Joint := Polynomial (Polynomial ℕ)

/-- Outer degree is duplication count, inner degree is loss count. -/
noncomputable def monomial (d l : ℕ) : Joint :=
  Polynomial.monomial d (Polynomial.monomial l 1)

noncomputable def jointProfile (s : SpeciesTree) (stem : Bool)
    (t : Tree) (c : s.State stem) : Joint :=
  dp (allowed s) (fun c d => compatible c.val d.val)
    (fun g d => monomial (vertexDup g d) (vertexLoss s g d))
    (fun d e => monomial 0 (s.edgeLoss d.val e.val)) t c

noncomputable def numberAtCost (s : SpeciesTree) (stem : Bool)
    (t : Tree) (c : s.State stem) (d l : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun a : Assignment (s.State stem) t =>
    Global (allowed s) (fun c d => compatible c.val d.val) t a ∧ root t a = c ∧
      cost vertexDup (fun _ _ => 0) t a = d ∧
      cost (vertexLoss s) (fun c d => s.edgeLoss c.val d.val) t a = l).card

end Tree

def chooseMin {C : Type*} (height : C → ℕ) (a b : C) : C :=
  if height a ≤ height b then a else b

def chooseMax {C : Type*} (height : C → ℕ) (a b : C) : C :=
  if height a ≤ height b then b else a

/-- The numerical ancestry test on a single root-to-tip path. Zero-based even
ranks are edges; odd ranks are vertices. -/
def rankCompatible (a b : ℕ) : Prop :=
  a < b ∨ (a = b ∧ a % 2 = 0)

/-- A finite system of concrete allowed ranks and directed gene edges. -/
def RankFeasible {V : Type*} (allow : V → ℕ → Prop) (edge : V → V → Prop)
    (a : V → ℕ) : Prop :=
  (∀ v, allow v (a v)) ∧ ∀ u v, edge u v → rankCompatible (a u) (a v)

def median (a b c : ℕ) : ℕ := max (min a b) (min (max a b) c)

def rankDistance (a b : ℕ) : ℕ := max a b - min a b

def totalDistance {V : Type*} [Fintype V] (a b : V → ℕ) : ℕ :=
  ∑ v, rankDistance (a v) (b v)

end HardRecon
