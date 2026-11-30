import Mathlib

/-! Concrete rooted binary trees and LCA depths. All integer scores agree with
nonnegative counts on `SameTaxa` pairs. The package is source-reviewed, uncompiled. -/
-- BEGIN SHARED DEFINITIONS
namespace RFEnvelopes
open scoped BigOperators

inductive Tree (α : Type*) where
  | leaf (label : α)
  | fork (left right : Tree α)
deriving DecidableEq, Repr

namespace Tree
variable {α : Type*} [DecidableEq α]

def labels : Tree α → Finset α
  | .leaf a => {a}
  | .fork l r => labels l ∪ labels r

def size : Tree α → ℕ
  | .leaf _ => 1
  | .fork l r => size l + size r

def Good : Tree α → Prop
  | .leaf _ => True
  | .fork l r => Good l ∧ Good r ∧ Disjoint l.labels r.labels

def internal : Tree α → Bool
  | .leaf _ => false
  | .fork _ _ => true

def rootDepth : Tree α → Finset α → ℕ
  | .leaf _, _ => 0
  | .fork l r, A =>
      if A ⊆ l.labels then 1 + rootDepth l A
      else if A ⊆ r.labels then 1 + rootDepth r A else 0

def sackin : Tree α → ℕ
  | .leaf _ => 0
  | .fork l r => sackin l + sackin r + size l + size r

def Caterpillar : Tree α → Prop
  | .leaf _ => True
  | .fork l r => Caterpillar l ∧ Caterpillar r ∧
      (l.internal = false ∨ r.internal = false)

def depthSum (s : Tree α) : Tree α → ℤ
  | .leaf _ => 0
  | .fork l r => (s.rootDepth (l.labels ∪ r.labels) : ℤ) +
      depthSum s l + depthSum s r

def leafSum (s : Tree α) (g : Tree α) : ℤ :=
  ∑ a ∈ g.labels, (s.rootDepth {a} : ℤ)

def equalEdges (s : Tree α) : Tree α → ℕ
  | .leaf _ => 0
  | .fork l r => equalEdges s l + equalEdges s r +
      (if s.rootDepth l.labels = s.rootDepth (l.labels ∪ r.labels) then 1 else 0) +
      (if s.rootDepth r.labels = s.rootDepth (l.labels ∪ r.labels) then 1 else 0)

def duplicates (s : Tree α) : Tree α → ℕ
  | .leaf _ => 0
  | .fork l r => duplicates s l + duplicates s r +
      (if s.rootDepth l.labels = s.rootDepth (l.labels ∪ r.labels) ∨
          s.rootDepth r.labels = s.rootDepth (l.labels ∪ r.labels) then 1 else 0)

def doubleDup (s : Tree α) : Tree α → ℕ
  | .leaf _ => 0
  | .fork l r => doubleDup s l + doubleDup s r +
      (if s.rootDepth l.labels = s.rootDepth (l.labels ∪ r.labels) ∧
          s.rootDepth r.labels = s.rootDepth (l.labels ∪ r.labels) then 1 else 0)

def oneDup (s : Tree α) : Tree α → ℕ
  | .leaf _ => 0
  | .fork l r => oneDup s l + oneDup s r +
      (if (s.rootDepth l.labels = s.rootDepth (l.labels ∪ r.labels)) ↔
          (s.rootDepth r.labels = s.rootDepth (l.labels ∪ r.labels)) then 0 else 1)

/-- Strict interior vertices of a path with these endpoint depths. -/
def edgeInterior (parent child : ℕ) : ℤ :=
  (child : ℤ) - parent - 1 + if parent = child then 1 else 0

def intermediates (s : Tree α) : Tree α → ℤ
  | .leaf _ => 0
  | .fork l r => intermediates s l + intermediates s r +
      edgeInterior (s.rootDepth (l.labels ∪ r.labels)) (s.rootDepth l.labels) +
      edgeInterior (s.rootDepth (l.labels ∪ r.labels)) (s.rootDepth r.labels)

def loss (s g : Tree α) : ℤ := intermediates s g + oneDup s g
/-- Source crossings, evaluated by the published Eulenstein--Mirkin--Vingron identity. -/
def crossings (s g : Tree α) : ℤ := loss s g - duplicates s g

def dc (s g : Tree α) : ℤ := loss s g - 2 * duplicates s g

def RootSpanning (s : Tree α) : Tree α → Prop
  | .leaf _ => True
  | .fork l r => s.rootDepth (l.labels ∪ r.labels) = 0 ∧
      RootSpanning s l ∧ RootSpanning s r

def SameTaxa (g s : Tree α) : Prop := g.Good ∧ s.Good ∧ g.labels = s.labels

/-- A concrete component. Its leaf count is at least two. -/
structure Component (α : Type*) [DecidableEq α] where
  gene : Tree α
  species : Tree α
  same : SameTaxa gene species
  nontrivial : 2 ≤ gene.size

/-- The conventional half Robinson--Foulds distance. -/
def clusters : Tree α → Finset (Finset α)
  | .leaf a => {{a}}
  | .fork l r => insert (l.labels ∪ r.labels) (clusters l ∪ clusters r)

def halfRF (g s : Tree α) : ℕ := (g.clusters \ s.clusters).card

/-- Publicly checkable common-cluster output. The decomposition/additivity theorem
uses Zheng--Zhang (2014), Lemma 3 and Section 3.3, for the RF/D/L framework.
The paper gives the local edge-path argument extending additivity to M; C follows
from C=L-D. The general construction is not re-proved in this Lean draft.
Crucially, no component score bounds are fields. -/
structure RFDecomposition (g s : Tree α) where
  components : List (Component α)
  rf_sum : (components.map (fun c => c.gene.size - 2)).sum = halfRF g s
  positive : ∀ c ∈ components, 3 ≤ c.gene.size
  intermediate_sum : (components.map (fun c => intermediates c.species c.gene)).sum =
    intermediates s g
  loss_sum : (components.map (fun c => loss c.species c.gene)).sum = loss s g
  crossing_sum : (components.map (fun c => crossings c.species c.gene)).sum =
    crossings s g

/-- An ordinary labelled caterpillar on 0,...,n. -/
def comb : ℕ → Tree ℕ
  | 0 => .leaf 0
  | n+1 => .fork (.leaf (n+1)) (comb n)

/-- A caterpillar with x in its deepest cherry, and other leaves 0,...,n. -/
def markedComb (x : ℕ) : ℕ → Tree ℕ
  | 0 => .fork (.leaf x) (.leaf 0)
  | n+1 => .fork (.leaf (n+1)) (markedComb x n)

/-- Add m common fresh root pendant taxa to a base on 0,...,k+1. -/
def pad (k : ℕ) : ℕ → Tree ℕ → Tree ℕ
  | 0, t => t
  | m+1, t => .fork (.leaf (k+2+m)) (pad k m t)

def defect (c : Component α) : ℕ := c.gene.size - 2

def MaximalComponent (c : Component α) : Prop :=
  c.species.Caterpillar ∧ RootSpanning c.species c.gene

def SingleMaximal (g s : Tree α) (d : RFDecomposition g s) : Prop :=
  ∃ c, d.components = [c] ∧ MaximalComponent c

end Tree
end RFEnvelopes
-- END SHARED DEFINITIONS
