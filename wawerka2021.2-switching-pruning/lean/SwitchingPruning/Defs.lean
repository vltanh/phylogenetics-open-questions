import Mathlib

/-! Canonical theorem-free definitions. Source-reviewed draft, not compiled.
The graph relation is literal; a switching picks one actual incoming arc at
each nonroot vertex. `Live` refers to leaf pruning BEFORE unary suppression. -/

namespace SwitchingPruning

open scoped BigOperators

inductive Walk {V : Type*} (E : V → V → Prop) : V → V → Prop
  | nil (v : V) : Walk E v v
  | cons {u v w : V} : E u v → Walk E v w → Walk E u w

structure RankedNetwork (V : Type*) where
  root : V
  arc : V → V → Prop
  rank : V → ℕ
  root_rank : rank root = 0
  increases : ∀ u v, arc u v → rank u < rank v
  parent_exists : ∀ v, v ≠ root → ∃ u, arc u v

structure Switching {V : Type*} (N : RankedNetwork V) where
  parent : V → V
  valid : ∀ v, v ≠ N.root → N.arc (parent v) v

def Switching.arc {V : Type*} {N : RankedNetwork V} (p : Switching N)
    (u v : V) : Prop := v ≠ N.root ∧ p.parent v = u

def Live {V : Type*} (E : V → V → Prop) (L : Set V) (v : V) : Prop :=
  ∃ l ∈ L, Walk E v l

def Prunes {V : Type*} (E : V → V → Prop) (L S : Set V) : Prop :=
  ∀ v ∈ S, ¬Live E L v

def AvoidArc {V : Type*} (E : V → V → Prop) (S : Set V) (u v : V) : Prop :=
  E u v ∧ u ∉ S ∧ v ∉ S

def ReachAvoid {V : Type*} (N : RankedNetwork V) (S : Set V) (v : V) : Prop :=
  v ∉ S ∧ Walk (AvoidArc N.arc S) N.root v

def LeavesReachable {V : Type*} (N : RankedNetwork V) (L S : Set V) : Prop :=
  N.root ∉ S ∧ ∀ l ∈ L, ReachAvoid N S l

/-- An ordinary loop-free cubic graph given by endpoints and three distinct
incident-edge ports at each vertex. This is input data, not a result oracle. -/
structure CubicGraph (n m : ℕ) where
  tail : Fin m → Fin n
  head : Fin m → Fin n
  no_loop : ∀ e, tail e ≠ head e
  port : Fin n → Fin 3 → Fin m
  port_injective : ∀ v, Function.Injective (port v)
  incidence : ∀ v e, (∃ j, port v j = e) ↔ tail e = v ∨ head e = v

def endpoint {n m : ℕ} (G : CubicGraph n m) (e : Fin m) (b : Bool) : Fin n :=
  if b then G.head e else G.tail e

def owner {n m : ℕ} (G : CubicGraph n m) (f : Fin m → Bool) (e : Fin m) : Fin n :=
  endpoint G e (f e)

def Cover {n m : ℕ} (G : CubicGraph n m) (C : Finset (Fin n)) : Prop :=
  ∀ e, G.tail e ∈ C ∨ G.head e ∈ C

def Independent {n m : ℕ} (G : CubicGraph n m) (I : Finset (Fin n)) : Prop :=
  ∀ e, ¬(G.tail e ∈ I ∧ G.head e ∈ I)

inductive Node (n m : ℕ)
  | spine (i : Fin (n - 1))
  | mark (v : Fin n)
  | branch (v : Fin n)
  | retic (e : Fin m)
  | leaf (e : Fin m)
  deriving DecidableEq, Fintype

def rootNode {n m : ℕ} (hn : 2 ≤ n) : Node n m :=
  .spine ⟨0, by omega⟩

/-- Explicit binary caterpillar, two-node incidence fans, reticulations and leaves. -/
def Arc {n m : ℕ} (G : CubicGraph n m) : Node n m → Node n m → Prop
  | .spine i, .spine j => j.val = i.val + 1
  | .spine i, .mark v => v.val = i.val ∨ (i.val + 2 = n ∧ v.val + 1 = n)
  | .mark u, .branch v => u = v
  | .mark v, .retic e => G.port v 0 = e
  | .branch v, .retic e => G.port v 1 = e ∨ G.port v 2 = e
  | .retic e, .leaf d => e = d
  | _, _ => False

def nodeRank {n m : ℕ} : Node n m → ℕ
  | .spine i => i.val
  | .mark _ => n
  | .branch _ => n + 1
  | .retic _ => n + 2
  | .leaf _ => n + 3

def taxonLeaves (n m : ℕ) : Set (Node n m) := {u | ∃ e, u = .leaf e}

def tag {n m : ℕ} (G : CubicGraph n m) (f : Fin m → Bool) : Node n m → Option (Fin n)
  | .spine _ => none
  | .mark v => some v
  | .branch v => some v
  | .retic e => some (owner G f e)
  | .leaf e => some (owner G f e)

/-- Select one endpoint's incoming arc at each reticulation; retain other arcs. -/
def SelectedArc {n m : ℕ} (G : CubicGraph n m) (f : Fin m → Bool)
    (u v : Node n m) : Prop :=
  Arc G u v ∧ match v with
    | .retic e => tag G f u = some (owner G f e)
    | _ => True

def IsSwitching {n m : ℕ} (G : CubicGraph n m) (hn : 2 ≤ n)
    (E : Node n m → Node n m → Prop) : Prop :=
  (∀ u v, E u v → Arc G u v) ∧
  (∀ u, ¬E u (rootNode hn)) ∧
  ∀ v, v ≠ rootNode hn → ∃! u, E u v

def portParent {n m : ℕ} (v : Fin n) (j : Fin 3) : Node n m :=
  if j = 0 then .mark v else .branch v

noncomputable def endpointSlot {n m : ℕ} (G : CubicGraph n m)
    (e : Fin m) (b : Bool) : Fin 3 :=
  Classical.choose ((G.incidence (endpoint G e b) e).mpr (by
    cases b <;> simp [endpoint]))

noncomputable def incidenceParent {n m : ℕ} (G : CubicGraph n m)
    (e : Fin m) (b : Bool) : Node n m :=
  portParent (endpoint G e b) (endpointSlot G e b)

def vertexTag {n m : ℕ} : Node n m → Option (Fin n)
  | .mark v => some v
  | .branch v => some v
  | _ => none

def spineParent {n : ℕ} (hn : 2 ≤ n) (v : Fin n) : Fin (n - 1) :=
  ⟨min v.val (n - 2), by have := Nat.min_le_right v.val (n - 2); omega⟩

noncomputable def inNeighbors {n m : ℕ} (G : CubicGraph n m) (v : Node n m) :
    Finset (Node n m) := by
  classical
  exact Finset.univ.filter (fun u => Arc G u v)

noncomputable def outNeighbors {n m : ℕ} (G : CubicGraph n m) (u : Node n m) :
    Finset (Node n m) := by
  classical
  exact Finset.univ.filter (fun v => Arc G u v)

def BinaryShape {n m : ℕ} (G : CubicGraph n m) (hn : 2 ≤ n) : Prop :=
  (inNeighbors G (rootNode hn)).card = 0 ∧
  (outNeighbors G (rootNode hn)).card = 2 ∧
  (∀ e, (inNeighbors G (.leaf e)).card = 1 ∧ (outNeighbors G (.leaf e)).card = 0) ∧
  (∀ e, (inNeighbors G (.retic e)).card = 2 ∧ (outNeighbors G (.retic e)).card = 1) ∧
  (∀ v, (inNeighbors G (.mark v)).card = 1 ∧ (outNeighbors G (.mark v)).card = 2) ∧
  (∀ v, (inNeighbors G (.branch v)).card = 1 ∧ (outNeighbors G (.branch v)).card = 2) ∧
  (∀ i, (.spine i : Node n m) ≠ rootNode hn →
    (inNeighbors G (.spine i)).card = 1 ∧ (outNeighbors G (.spine i)).card = 2)

noncomputable def used {n m : ℕ} (G : CubicGraph n m) (f : Fin m → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.image (owner G f)

noncomputable def survivors {n m : ℕ} (G : CubicGraph n m) (f : Fin m → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => Live (SelectedArc G f) (taxonLeaves n m) (.mark v))

noncomputable def prunedMarks {n m : ℕ} (G : CubicGraph n m) (f : Fin m → Bool) : Finset (Fin n) :=
  Finset.univ \ survivors G f

def markedSet {n m : ℕ} (I : Finset (Fin n)) : Set (Node n m) :=
  {u | ∃ v ∈ I, u = .mark v}

def weight {n : ℕ} (w : Fin n → ℕ) (C : Finset (Fin n)) : ℕ := ∑ v ∈ C, w v

def SurvivalFeasible {n m : ℕ} (G : CubicGraph n m) (w : Fin n → ℕ) (k : ℕ) : Prop :=
  ∃ f : Fin m → Bool, weight w (survivors G f) ≤ k

def CoverFeasible {n m : ℕ} (G : CubicGraph n m) (w : Fin n → ℕ) (k : ℕ) : Prop :=
  ∃ C : Finset (Fin n), Cover G C ∧ weight w C ≤ k

def PruningFeasible {n m : ℕ} (G : CubicGraph n m) (w : Fin n → ℕ) (k : ℕ) : Prop :=
  ∃ f : Fin m → Bool, k ≤ weight w (prunedMarks G f)

def IndependentFeasible {n m : ℕ} (G : CubicGraph n m) (w : Fin n → ℕ) (k : ℕ) : Prop :=
  ∃ I : Finset (Fin n), Independent G I ∧ k ≤ weight w I

end SwitchingPruning
