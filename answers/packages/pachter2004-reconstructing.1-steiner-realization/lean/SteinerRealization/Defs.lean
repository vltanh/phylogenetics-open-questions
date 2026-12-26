import Mathlib

/-!
Literal finite connector trees and the precise external pairwise-reduction
interface.  No Steiner-preservation assertion occurs in that interface.

The graph interpretation uses the ordinary shortest-path distance of a finite
nonnegative weighted graph.  A connector edge may be expanded to a shortest
path; repeated labels at internal nodes allow zero-cost binarization.
-/

namespace SteinerRealization

open Finset
open scoped BigOperators

inductive Connector (V : Type*) where
  | leaf : V → Connector V
  | fork : V → Connector V → Connector V → Connector V

namespace Connector

variable {V : Type*} [DecidableEq V]

def leaves : Connector V → Finset V
  | .leaf v => {v}
  | .fork _ l r => l.leaves ∪ r.leaves

def leafCount : Connector V → ℕ
  | .leaf _ => 1
  | .fork _ l r => l.leafCount + r.leafCount

def branches : Connector V → Finset V
  | .leaf _ => ∅
  | .fork v l r => insert v (l.branches ∪ r.branches)

def branchCount : Connector V → ℕ
  | .leaf _ => 0
  | .fork _ l r => 1 + l.branchCount + r.branchCount

def nodes : Connector V → Finset V
  | .leaf v => {v}
  | .fork v l r => insert v (l.nodes ∪ r.nodes)

def cost (d : V → V → ℝ) : V → Connector V → ℝ
  | p, .leaf v => d p v
  | p, .fork v l r => d p v + cost d v l + cost d v r

end Connector

variable {V : Type*} [DecidableEq V]

/-- Root at a terminal; all other terminals occur once among the leaves. -/
structure Witness (A : Finset V) where
  root : V
  root_mem : root ∈ A
  body : Connector V
  leaves_eq : body.leaves = A.erase root
  leafCount_eq : body.leafCount = (A.erase root).card

namespace Witness

def sites {A : Finset V} (t : Witness A) : Finset V :=
  insert t.root t.body.nodes

def internal {A : Finset V} (t : Witness A) : Finset V :=
  t.body.branches

def weight {A : Finset V} (t : Witness A) (d : V → V → ℝ) : ℝ :=
  t.body.cost d t.root

end Witness

/-- Finite graph data after passing to its shortest-path distance. -/
structure Network (V : Type*) where
  sites : Finset V
  distance : V → V → ℝ
  totalLength : ℝ

variable {I : Type*}

/-- Exact Steiner values: every connector is a lower bound, and one attains it. -/
structure Realizes (N : Network V) (A : I → Finset V) (D : I → ℝ) : Prop where
  lower : ∀ i (t : Witness (A i)), t.sites ⊆ N.sites →
    D i ≤ t.weight N.distance
  attained : ∀ i, ∃ t : Witness (A i),
    t.sites ⊆ N.sites ∧ t.weight N.distance = D i

/-- The only imported graph sparsification specification.  It concerns pairs,
    surviving sites, and total edge length; it does not mention Steiner values. -/
structure PairwiseReduction (N M : Network V) (W : Finset V) : Prop where
  surviving : M.sites ⊆ N.sites
  kept : W ⊆ M.sites
  noncontracting : ∀ u ∈ M.sites, ∀ v ∈ M.sites,
    N.distance u v ≤ M.distance u v
  dist_eq : ∀ u ∈ W, ∀ v ∈ W, N.distance u v = M.distance u v
  length_le : M.totalLength ≤ N.totalLength

/-- A convenient explicit polynomial, weaker than the source's pair count. -/
def pairBudget (s : ℕ) : ℕ := s + s ^ 4

/-- Published pairwise result, exposed as a parameter rather than a new axiom.
    `Allowed` lets the application retain the class of actual finite graphs. -/
def PairwiseSparsifier (Allowed : Network V → Prop) : Prop :=
  ∀ N, Allowed N → ∀ W : Finset V, W.Nonempty → W ⊆ N.sites →
    ∃ M, Allowed M ∧ PairwiseReduction N M W ∧ M.sites.card ≤ pairBudget W.card

def protectionSize [Fintype I] (X : Finset V) (A : I → Finset V) : ℕ :=
  X.card + ∑ i, ((A i).card - 2)

def protectedSites [Fintype I] (X : Finset V)
    (A : I → Finset V) (w : ∀ i, Witness (A i)) : Finset V :=
  X ∪ Finset.univ.biUnion (fun i => (w i).internal)

end SteinerRealization
