module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace SupportCycleSearch

abbrev Arc := Nat × Nat

structure Network where
  vertices : Finset Nat
  arcs : Finset Arc
  root : Nat

def InDegree (arcs : Finset Arc) (u : Nat) : Nat :=
  (arcs.filter fun a => a.2 = u).card

def OutDegree (arcs : Finset Arc) (u : Nat) : Nat :=
  (arcs.filter fun a => a.1 = u).card

def DirectedReach (arcs : Finset Arc) :=
  Relation.ReflTransGen (fun u v : Nat => (u, v) ∈ arcs)

def AlmostBinary (N : Network) : Prop :=
  N.root ∈ N.vertices ∧ InDegree N.arcs N.root = 0 ∧ 0 < OutDegree N.arcs N.root ∧
  (∀ a ∈ N.arcs, a.1 ∈ N.vertices ∧ a.2 ∈ N.vertices ∧
    ¬ DirectedReach N.arcs a.2 a.1) ∧
  (∀ v ∈ N.vertices, v ≠ N.root → 0 < InDegree N.arcs v) ∧
  (∀ v ∈ N.vertices, InDegree N.arcs v ≤ 2 ∧ OutDegree N.arcs v ≤ 2) ∧
  (∀ v ∈ N.vertices, OutDegree N.arcs v = 0 → InDegree N.arcs v = 1)

def IsSupport (N : Network) (S : Finset Arc) : Prop :=
  S ⊆ N.arcs ∧
  (∀ u ∈ N.vertices, u ≠ N.root → 0 < InDegree S u) ∧
  (∀ u ∈ N.vertices, 0 < OutDegree N.arcs u → 0 < OutDegree S u)

def Arborescence (N : Network) (T : Finset Arc) : Prop :=
  T ⊆ N.arcs ∧ ∀ u ∈ N.vertices, u ≠ N.root → InDegree T u = 1

def Adjacent (arcs : Finset Arc) (u v : Nat) : Prop :=
  (u, v) ∈ arcs ∨ (v, u) ∈ arcs

def ConnectedOn (arcs : Finset Arc) (vertices : Finset Nat) : Prop :=
  ∀ u ∈ vertices, ∀ v ∈ vertices,
    Relation.ReflTransGen
      (fun a b => a ∈ vertices ∧ b ∈ vertices ∧ Adjacent arcs a b) u v

def TwoConnected (arcs : Finset Arc) (vertices : Finset Nat) : Prop :=
  3 ≤ vertices.card ∧ ConnectedOn arcs vertices ∧
  ∀ v ∈ vertices, ConnectedOn arcs (vertices.erase v)

def Within (arcs : Finset Arc) (vertices : Finset Nat) : Finset Arc :=
  arcs.filter fun a => a.1 ∈ vertices ∧ a.2 ∈ vertices

/-- The largest induced two-connected subgraph rank is the largest block rank.
    Bridge blocks contribute zero. -/
def LevelAtMost (vertices : Finset Nat) (arcs : Finset Arc) (k : Nat) : Prop :=
  ∀ W ⊆ vertices, TwoConnected arcs W → (Within arcs W).card + 1 ≤ W.card + k

def LevelBased (N : Network) (k : Nat) : Prop :=
  ∃ S : Finset Arc, IsSupport N S ∧ LevelAtMost N.vertices S k

def UndirectedPairs (p : List Nat) : List Arc := p.zip (p.drop 1)

def IsPath (T : Finset Arc) (u v : Nat) (p : List Nat) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ p.Nodup ∧
  ∀ a ∈ UndirectedPairs p, Adjacent T a.1 a.2

def PathUses (T : Finset Arc) (chord treeArc : Arc) : Prop :=
  treeArc ∈ T ∧ ∃ p, IsPath T chord.1 chord.2 p ∧
    (treeArc ∈ UndirectedPairs p ∨ (treeArc.2, treeArc.1) ∈ UndirectedPairs p)

def Overlap (T : Finset Arc) (e f : Arc) : Prop :=
  e ≠ f ∧ ∃ a, PathUses T e a ∧ PathUses T f a

def ChordConnected (T S : Finset Arc) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S,
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Overlap T a b) e f

def Fits (T S : Finset Arc) (k : Nat) : Prop :=
  ∀ C ⊆ S, ChordConnected T C → C.card ≤ k

def SelectsDeficiencies (N : Network) (T S : Finset Arc) : Prop :=
  S ⊆ N.arcs ∧ Disjoint T S ∧
  ∀ u ∈ N.vertices,
    OutDegree S u = if 0 < OutDegree N.arcs u ∧ OutDegree T u = 0 then 1 else 0

def NontrivialBlock (N : Network) (W : Finset Nat) : Prop :=
  W ⊆ N.vertices ∧ TwoConnected N.arcs W ∧
  ∀ V, V ⊆ N.vertices → W ⊆ V → TwoConnected N.arcs V → V = W

def InputBlock (N : Network) (W : Finset Nat) : Prop :=
  NontrivialBlock N W ∨
    (W ⊆ N.vertices ∧ W.card = 2 ∧ (Within N.arcs W).card = 1 ∧
      ¬ ∃ V, NontrivialBlock N V ∧ W ⊆ V)

def LocalSupport (N : Network) (W : Finset Nat) (S : Finset Arc) : Prop :=
  let A := Within N.arcs W
  S ⊆ A ∧
  (∀ u ∈ W, 0 < InDegree A u → 0 < InDegree S u) ∧
  (∀ u ∈ W, 0 < OutDegree A u → OutDegree A u = OutDegree N.arcs u →
    0 < OutDegree S u)

end SupportCycleSearch

namespace SupportCycleSearchChallenge

open SupportCycleSearch

/-- Block rank equals the maximum size of an edge-overlap component. -/
theorem level_iff_fundamental_overlap (N : Network) (hN : AlmostBinary N)
    (T S : Finset Arc) (hT : Arborescence N T) (hS : S ⊆ N.arcs)
    (hDisjoint : Disjoint T S) (k : Nat) :
    LevelAtMost N.vertices (T ∪ S) k ↔ Fits T S k := by
  sorry

/-- Select exactly one chord from each original nonleaf made into a tree leaf. -/
theorem level_based_iff_path_choices (N : Network) (hN : AlmostBinary N) (k : Nat) :
    LevelBased N k ↔
      ∃ T S : Finset Arc, Arborescence N T ∧ SelectsDeficiencies N T S ∧ Fits T S k := by
  sorry

/-- The finite constraints rule out simultaneously selected connected sets of size k+1. -/
theorem fits_iff_forbids_connected_sets (T S : Finset Arc) (k : Nat) :
    Fits T S k ↔ ¬ ∃ C ⊆ S, C.card = k + 1 ∧ ChordConnected T C := by
  sorry

/-- At threshold one the forbidden selections are pairs, giving the 2-SAT test. -/
theorem fits_one_iff_pairwise_disjoint (T S : Finset Arc) :
    Fits T S 1 ↔ ∀ e ∈ S, ∀ f ∈ S, ¬ Overlap T e f := by
  sorry

/-- Level decision separates across the input blocks, including bridges. -/
theorem level_based_iff_local_blocks (N : Network) (hN : AlmostBinary N) (k : Nat) :
    LevelBased N k ↔ ∀ W, InputBlock N W →
      ∃ S : Finset Arc, LocalSupport N W S ∧ LevelAtMost W S k := by
  sorry

end SupportCycleSearchChallenge
