import Mathlib

/-! Definitions for the fixed-host construction.  Vertex and edge numbers are
    exactly those in Figure 1 / the host table of the paper. -/
namespace FixedTimeCophylogeny

abbrev Color := Fin 3
abbrev HostVertex := Fin 12
abbrev HostEdge := Fin 16

def hSource : HostEdge → HostVertex :=
  ![0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 8, 9, 10]
def hTarget : HostEdge → HostVertex :=
  ![1, 3, 2, 4, 5, 6, 7, 6, 8, 7, 8, 9, 9, 10, 10, 11]

def hTime (m : ℕ) : HostVertex → ℕ :=
  ![1, m+1, m+2, m+3, m+3, m+3, m+4, m+4, m+4,
    m+9, m+10, m+11]

def live (m t : ℕ) (e : HostEdge) : Prop :=
  hTime m (hSource e) < t ∧ t ≤ hTime m (hTarget e)

/-- The reflexive directed reachability table of the literal host. -/
def descendants : HostVertex → Finset HostVertex :=
  ![Finset.univ,
    {1,2,3,4,5,6,7,8,9,10,11},
    {2,4,5,6,7,8,9,10,11},
    {3,6,7,9,10,11}, {4,6,8,9,10,11}, {5,7,8,9,10,11},
    {6,9,10,11}, {7,9,10,11}, {8,10,11}, {9,10,11}, {10,11}, {11}]

def reaches (u v : HostVertex) : Prop := v ∈ descendants u

/-- A path with at most k arcs, represented by finite Boolean search. -/
def pathWithin : ℕ → HostVertex → HostVertex → Bool
  | 0, u, v => decide (u = v)
  | k+1, u, v => decide (u = v ∨ ∃ e : HostEdge,
      hSource e = u ∧ pathWithin k (hTarget e) v = true)

/-- The child remains on the parental lineage or follows a host path. -/
def stays (parent child : HostEdge) : Prop :=
  parent = child ∨ reaches (hTarget parent) (hSource child)

/-- The child's image is reachable through this first host arc. -/
def through (first child : HostEdge) : Prop :=
  first = child ∨ reaches (hTarget first) (hSource child)

/-- Codivergence: the two children use distinct first outgoing host arcs. -/
def fork (parent left right : HostEdge) : Prop :=
  ∃ a b : HostEdge, a ≠ b ∧ hSource a = hTarget parent ∧
    hSource b = hTarget parent ∧ through a left ∧ through b right

def pairEdge : Color → HostEdge := ![1,3,4]
def colorEdge : Color → HostEdge := ![11,12,13]

def readColor (e : HostEdge) : Color :=
  if e = 11 then 0 else if e = 12 then 1 else 2

def pairOf (a b : Color) : Color :=
  if a = 0 ∨ b = 0 then (if a = 1 ∨ b = 1 then 0 else 1) else 2

/-- An ordered incidence presentation of a loopless 4-regular multigraph.
    It is data, not a colouring certificate. Every ordinary 4-regular graph
    obtains one by ordering its four incidences at each vertex. -/
structure Incidence (n m : ℕ) where
  port : (Fin m × Fin 2) ≃ (Fin n × Fin 4)
  noLoop : ∀ e, (port (e, 0)).1 ≠ (port (e, 1)).1

def attach : Fin 4 → Fin 3 := ![0,0,1,2]

def endpoint {n m : ℕ} (I : Incidence n m) (e : Fin m) (side : Fin 2) : Fin n :=
  (I.port (e, side)).1

def portMerge {n m : ℕ} (I : Incidence n m) (e : Fin m) (side : Fin 2) : Fin 3 :=
  attach (I.port (e, side)).2

/-- Parasite node set: the binary splitter comb, edge tests, three merger
    nodes per input vertex, and one parasite tip per input vertex. -/
abbrev ParasiteNode (n m : ℕ) :=
  Fin (m-1) ⊕ (Fin m ⊕ ((Fin n × Fin 3) ⊕ Fin n))

structure Assignment (n m : ℕ) where
  stem : Fin (m-1) → HostEdge
  test : Fin m → HostEdge
  merge : Fin n → Fin 3 → HostEdge
  tip : Fin n → HostEdge

/-- Exactly the singleton time windows of the constructed instance. -/
def timed {n m : ℕ} (A : Assignment n m) : Prop :=
  (∀ i, live m (i.val+2) (A.stem i)) ∧
  (∀ e, live m (m+3) (A.test e)) ∧
  (∀ v j, live m (m+5+j.val) (A.merge v j)) ∧
  (∀ v, A.tip v = 15)

/-- The equivalent, convenient description of the live host positions. -/
def allowed {n m : ℕ} (A : Assignment n m) : Prop :=
  (∀ i, A.stem i = 0) ∧
  (∀ e, ∃ k, A.test e = pairEdge k) ∧
  (∀ v j, ∃ c, A.merge v j = colorEdge c) ∧
  (∀ v, A.tip v = 15)

def firstChild {n m : ℕ} (A : Assignment n m) (i : Fin (m-1)) : HostEdge :=
  A.test ⟨i.val, by have := i.isLt; omega⟩

def secondChild {n m : ℕ} (hm : 2 ≤ m) (A : Assignment n m)
    (i : Fin (m-1)) : HostEdge :=
  if h : i.val+1 < m-1 then A.stem ⟨i.val+1,h⟩
  else A.test ⟨m-1, by omega⟩

/-- Source event rules specialized to the literal constructed graph.
    Stem nodes are duplications, edge tests are codivergences, and merger
    nodes have one child and therefore cannot switch that only child.
    The final clause includes the merger-to-tip arcs. -/
def localRules {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (A : Assignment n m) : Prop :=
  (∀ i, stays (A.stem i) (firstChild A i) ∨
    stays (A.stem i) (secondChild hm A i)) ∧
  (∀ e, fork (A.test e)
    (A.merge (endpoint I e 0) (portMerge I e 0))
    (A.merge (endpoint I e 1) (portMerge I e 1))) ∧
  (∀ v, stays (A.merge v 0) (A.merge v 1) ∧
    stays (A.merge v 1) (A.merge v 2) ∧ stays (A.merge v 2) (A.tip v))

def feasible {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (A : Assignment n m) : Prop := timed A ∧ localRules I hm A

def proper {n m : ℕ} (I : Incidence n m) (c : Fin n → Color) : Prop :=
  ∀ e, c (endpoint I e 0) ≠ c (endpoint I e 1)

def decode {n m : ℕ} (A : Assignment n m) (v : Fin n) : Color :=
  readColor (A.merge v 0)

def encode {n m : ℕ} (I : Incidence n m) (c : Fin n → Color) : Assignment n m where
  stem := fun _ => 0
  test := fun e => pairEdge (pairOf (c (endpoint I e 0)) (c (endpoint I e 1)))
  merge := fun v _ => colorEdge (c v)
  tip := fun _ => 15

/-- The source charges events per outgoing parasite arc. -/
def fixedScore (m n : ℕ) : ℕ := 2*(m-1)+3*n

end FixedTimeCophylogeny
