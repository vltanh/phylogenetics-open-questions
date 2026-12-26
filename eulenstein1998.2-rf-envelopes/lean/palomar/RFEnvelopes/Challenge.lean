import Mathlib

/-! Standalone Palomar Challenge. The seven deliberate holes are
confined to this file. All other Lean sources contain draft proof terms. -/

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

namespace RFEnvelopesChallenge
open RFEnvelopes RFEnvelopes.Tree

-- BEGIN TARGET energy
theorem energy {α : Type*} [DecidableEq α] (g s : Tree α) (h : SameTaxa g s) :
    intermediates s g + depthSum s g + 2 * g.size - 2 = s.sackin + equalEdges s g:= by
  sorry
-- END TARGET energy

-- BEGIN TARGET component_bounds
theorem component_bounds {α : Type*} [DecidableEq α] (c : Component α) :
    2 * intermediates c.species c.gene ≤ (c.gene.size : ℤ)^2 - c.gene.size - 2 ∧
    2 * crossings c.species c.gene ≤ (c.gene.size : ℤ)^2 - c.gene.size - 2 ∧
    2 * loss c.species c.gene ≤ (c.gene.size : ℤ)^2 + c.gene.size - 6:= by
  sorry
-- END TARGET component_bounds

-- BEGIN TARGET component_equality
theorem component_equality {α : Type*} [DecidableEq α] (c : Component α) :
    (2 * intermediates c.species c.gene = (c.gene.size : ℤ)^2 - c.gene.size - 2 ↔
      MaximalComponent c) ∧
    (2 * crossings c.species c.gene = (c.gene.size : ℤ)^2 - c.gene.size - 2 ↔
      MaximalComponent c) ∧
    (2 * loss c.species c.gene = (c.gene.size : ℤ)^2 + c.gene.size - 6 ↔
      MaximalComponent c) ∧
    (MaximalComponent c → doubleDup c.species c.gene = 0 ∧
      duplicates c.species c.gene = c.gene.size - 2 ∧
      oneDup c.species c.gene = c.gene.size - 2):= by
  sorry
-- END TARGET component_equality

-- BEGIN TARGET rf_bounds
theorem rf_bounds {α : Type*} [DecidableEq α] (g s : Tree α)
    (d : RFDecomposition g s) :
    2 * intermediates s g ≤ (halfRF g s : ℤ) * (halfRF g s + 3) ∧
    2 * crossings s g ≤ (halfRF g s : ℤ) * (halfRF g s + 3) ∧
    2 * loss s g ≤ (halfRF g s : ℤ) * (halfRF g s + 5):= by
  sorry
-- END TARGET rf_bounds

-- BEGIN TARGET rf_equality
theorem rf_equality {α : Type*} [DecidableEq α] (g s : Tree α)
    (d : RFDecomposition g s) (hk : 0 < halfRF g s) :
    (2 * intermediates s g = (halfRF g s : ℤ) * (halfRF g s + 3) ↔ SingleMaximal g s d) ∧
    (2 * crossings s g = (halfRF g s : ℤ) * (halfRF g s + 3) ↔ SingleMaximal g s d) ∧
    (2 * loss s g = (halfRF g s : ℤ) * (halfRF g s + 5) ↔ SingleMaximal g s d):= by
  sorry
-- END TARGET rf_equality

-- BEGIN TARGET sharpness
theorem sharpness (k m : ℕ) :
    SameTaxa (pad k m (markedComb (k+1) k)) (pad k m (comb (k+1))) ∧
    (pad k m (markedComb (k+1) k)).size = k+2+m ∧
    halfRF (pad k m (markedComb (k+1) k)) (pad k m (comb (k+1))) = k ∧
    2 * intermediates (pad k m (comb (k+1))) (pad k m (markedComb (k+1) k)) =
      (k : ℤ)*(k+3) ∧
    2 * crossings (pad k m (comb (k+1))) (pad k m (markedComb (k+1) k)) =
      (k : ℤ)*(k+3) ∧
    2 * loss (pad k m (comb (k+1))) (pad k m (markedComb (k+1) k)) =
      (k : ℤ)*(k+5):= by
  sorry
-- END TARGET sharpness

-- BEGIN TARGET pendant
theorem pendant (g s : Tree ℕ) (h : SameTaxa g s) (x : ℕ) (hx : x ∉ s.labels) :
    SameTaxa (fork (leaf x) g) (fork (leaf x) s) ∧
    intermediates (fork (leaf x) s) (fork (leaf x) g) = intermediates s g ∧
    crossings (fork (leaf x) s) (fork (leaf x) g) = crossings s g ∧
    loss (fork (leaf x) s) (fork (leaf x) g) = loss s g ∧
    halfRF (fork (leaf x) g) (fork (leaf x) s) = halfRF g s:= by
  sorry
-- END TARGET pendant

end RFEnvelopesChallenge
