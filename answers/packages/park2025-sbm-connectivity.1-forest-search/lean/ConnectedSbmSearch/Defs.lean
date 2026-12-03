module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace ConnectedSbmSearch

abbrev Edge (n : Nat) := Fin n × Fin n
abbrev Partition (n : Nat) := Finset (Finset (Fin n))
abbrev Element (n d : Nat) := Sum (Edge n) (Fin d)

def canonical {n : Nat} (edges : Finset (Edge n)) : Prop :=
  ∀ edge ∈ edges, edge.1 < edge.2

def adjacent {n : Nat} (edges : Finset (Edge n)) (u v : Fin n) : Prop :=
  (u, v) ∈ edges ∨ (v, u) ∈ edges

noncomputable def vertexComponent {n : Nat} (edges : Finset (Edge n))
    (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun w => Relation.EqvGen (adjacent edges) v w)

noncomputable def components {n : Nat} (edges : Finset (Edge n)) : Partition n :=
  Finset.univ.image (vertexComponent edges)

def inducedEdges {n : Nat} (edges : Finset (Edge n)) (block : Finset (Fin n)) :
    Finset (Edge n) :=
  edges.filter (fun e => e.1 ∈ block ∧ e.2 ∈ block)

def connectedInduced {n : Nat} (edges : Finset (Edge n)) (block : Finset (Fin n)) : Prop :=
  block.Nonempty ∧
    ∀ u ∈ block, ∀ v ∈ block, Relation.EqvGen (adjacent (inducedEdges edges block)) u v

def isPartition {n : Nat} (blocks : Partition n) : Prop :=
  (∀ block ∈ blocks, block.Nonempty) ∧
    blocks.biUnion id = Finset.univ ∧
    ∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C → Disjoint B C

def feasible {n : Nat} (edges : Finset (Edge n)) (lo hi : Nat) (blocks : Partition n) : Prop :=
  isPartition blocks ∧ lo ≤ blocks.card ∧ blocks.card ≤ hi ∧
    ∀ block ∈ blocks, connectedInduced edges block

def transferVertex {n : Nat} (from to : Partition n) : Prop :=
  ∃ source ∈ from, ∃ destination ∈ from, source ≠ destination ∧
    ∃ vertex ∈ source,
      to = insert (source.erase vertex) (insert (insert vertex destination)
        ((from.erase source).erase destination))

def star : Finset (Edge 4) := {(0, 1), (0, 2), (0, 3)}

noncomputable def spanningTreeCount {n : Nat}
    (edges : Finset (Edge n)) (block : Finset (Fin n)) : Nat := by
  classical
  exact ((inducedEdges edges block).powerset.filter fun forest =>
    connectedInduced forest block ∧ forest.card + 1 = block.card).card

def ground {n : Nat} (edges : Finset (Edge n)) (d : Nat) : Finset (Element n d) :=
  edges.image Sum.inl ∪ Finset.univ.image Sum.inr

def realPart {n d : Nat} (edges : Finset (Edge n)) (state : Finset (Element n d)) :
    Finset (Edge n) :=
  edges.filter (fun edge => Sum.inl edge ∈ state)

noncomputable def states {n : Nat} (edges : Finset (Edge n)) (lo hi : Nat) :
    Finset (Finset (Element n (hi - lo))) := by
  classical
  exact (ground edges (hi - lo)).powerset.filter fun state =>
    state.card = n - lo ∧
    (realPart edges state).card + (components (realPart edges state)).card = n

noncomputable def project {n d : Nat} (edges : Finset (Edge n))
    (state : Finset (Element n d)) : Partition n :=
  components (realPart edges state)

noncomputable def multiplicity {n : Nat} (edges : Finset (Edge n))
    (lo hi : Nat) (blocks : Partition n) : Nat :=
  (hi - lo).choose (blocks.card - lo) * ∏ block ∈ blocks, spanningTreeCount edges block

noncomputable def liftedWeight {n : Nat} (edges : Finset (Edge n)) (lo hi : Nat)
    (weight : Partition n → ℝ) (state : Finset (Element n (hi - lo))) : ℝ :=
  weight (project edges state) / (multiplicity edges lo hi (project edges state) : ℝ)

def completions {Elt : Type*} [DecidableEq Elt] (groundSet : Finset Elt)
    (bases : Finset (Finset Elt)) (remaining : Finset Elt) : Finset Elt :=
  groundSet.filter (fun e => e ∉ remaining ∧ insert e remaining ∈ bases)

noncomputable def downUp {Elt : Type*} [DecidableEq Elt] (groundSet : Finset Elt)
    (bases : Finset (Finset Elt)) (x y : Finset Elt) : ℝ :=
  (∑ e ∈ x, (∑ f ∈ completions groundSet bases (x.erase e),
    if insert f (x.erase e) = y then (1 : ℝ) else 0) /
      ((completions groundSet bases (x.erase e)).card : ℝ)) / (x.card : ℝ)

noncomputable def normalize {State : Type*} [Fintype State] (weight : State → ℝ) :
    State → ℝ :=
  fun x => weight x / (∑ y, weight y)

noncomputable def metropolis {State : Type*} [Fintype State] [DecidableEq State]
    (proposal : State → State → ℝ) (weight : State → ℝ) (x y : State) : ℝ :=
  if x = y then
    1 - ∑ z ∈ Finset.univ.erase x, proposal x z * min 1 (weight z / weight x)
  else
    proposal x y * min 1 (weight y / weight x)

def applyKernel {State : Type*} [Fintype State] (kernel : State → State → ℝ)
    (f : State → ℝ) (x : State) : ℝ :=
  ∑ y, kernel x y * f y

noncomputable def entropy {State : Type*} [Fintype State] (law f : State → ℝ) : ℝ :=
  let mean := ∑ x, law x * f x
  (∑ x, law x * f x * Real.log (f x)) - mean * Real.log mean

noncomputable def jensenTerm (z a : ℝ) : ℝ := z * Real.log (z / a) - z + a

noncomputable def tvDistance {State : Type*} [Fintype State] (a b : State → ℝ) : ℝ :=
  (∑ x, |a x - b x|) / 2

def pushLaw {State : Type*} [Fintype State] (kernel : State → State → ℝ)
    (law : State → ℝ) (x : State) : ℝ :=
  ∑ y, law y * kernel y x

def advance {State : Type*} [Fintype State] (kernel : State → State → ℝ)
    (initial : State → ℝ) : Nat → State → ℝ
  | 0 => initial
  | steps + 1 => pushLaw kernel (advance kernel initial steps)

def isStochastic {State : Type*} [Fintype State] (p : State → State → ℝ) : Prop :=
  (∀ x y, 0 ≤ p x y) ∧ ∀ x, ∑ y, p x y = 1

def isLaw {State : Type*} [Fintype State] (law : State → ℝ) : Prop :=
  (∀ x, 0 ≤ law x) ∧ ∑ x, law x = 1

end ConnectedSbmSearch
