module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.Field.Rat

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset


inductive Event where
  | leaf | speciation | duplication | transfer
  deriving DecidableEq, Repr

structure Input (V S : Type) [Fintype V] [DecidableEq V] where
  root : V
  parent : V → V
  depth : V → ℕ
  height : V → ℕ
  event : V → Event
  crossed : V → Bool
  species : V → S
  root_parent : parent root = root
  root_depth : depth root = 0
  root_internal : event root ≠ .leaf
  root_vertical : crossed root = false
  parent_depth : ∀ v, v ≠ root → depth (parent v) < depth v
  child_height : ∀ v, v ≠ root → height v < height (parent v)
  leaf_iff : ∀ u, event u = .leaf ↔ ∀ v, v ≠ root → parent v ≠ u
  branching : ∀ u, event u ≠ .leaf →
    2 ≤ ((univ : Finset V).filter fun v => v ≠ root ∧ parent v = u).card
  vertical_child : ∀ u, event u ≠ .leaf →
    ∃ v, v ≠ root ∧ parent v = u ∧ crossed v = false
  transfer_child : ∀ u, event u = .transfer → ∃ v, v ≠ root ∧ parent v = u ∧ crossed v = true
  transfer_source : ∀ v, crossed v = true → event (parent v) = .transfer
  species_surjective : ∀ s, ∃ v, event v = .leaf ∧ species v = s

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

variable (I : Input V S)

def VEdge (u v : V) : Prop := v ≠ I.root ∧ I.parent v = u ∧ I.crossed v = false

def VReach (u v : V) : Prop := Relation.ReflTransGen (VEdge I) u v

def Support (u : V) (s : S) : Prop :=
  ∃ v, I.event v = .leaf ∧ (VReach I) u v ∧ I.species v = s

structure Observed : Prop where
  nonzero : ∃ v, I.crossed v = true
  speciation : ∀ u, I.event u = .speciation →
    ∃ v w, v ≠ I.root ∧ I.parent v = u ∧ w ≠ I.root ∧ I.parent w = u ∧
      (∀ s, ¬ ((Support I) v s ∧ (Support I) w s))
  transfer : ∀ v, I.crossed v = true →
    ∀ s, ¬ ((Support I) (I.parent v) s ∧ (Support I) v s)

abbrev Leaf := {v : V // I.event v = .leaf}

abbrev Inner := {v : V // I.event v ≠ .leaf}

abbrev Transfer := {v : V // I.crossed v = true}

abbrev Child (u : V) := {v : V // v ≠ I.root ∧ I.parent v = u}

omit [Fintype S] [DecidableEq S] in
theorem transferred_ne_root {v : V} (h : I.crossed v = true) : v ≠ I.root := by
  intro hv
  subst v
  simp [I.root_vertical] at h

omit [Fintype S] [DecidableEq S] in
theorem parent_internal {v : V} (h : v ≠ I.root) : I.event (I.parent v) ≠ .leaf := by
  intro hp
  exact (I.leaf_iff (I.parent v)).mp hp v h rfl

def ghostLeaf (t : (Transfer I)) : V :=
  if h : ∃ v, I.event v = .leaf ∧ VReach I (I.parent t.val) v then Classical.choose h
  else t.val

abbrev Occurrence := Sum (Leaf I) (Transfer I)

def label : (Occurrence I) → S
  | .inl v => I.species v.val
  | .inr t => I.species ((ghostLeaf I) t)

def multiplicity (s : S) : ℕ :=
  ((univ : Finset (Occurrence I)).filter fun o => (label I) o = s).card

abbrev Copies (s : S) := {o : (Occurrence I) // (label I) o = s}

abbrev Repeated := {s : S // 2 ≤ (multiplicity I) s}

inductive Node (I : Input V S) where
  | plant | crown
  | inner (v : (Inner I))
  | joint (s : (Repeated I))
  | tip (s : S)
  deriving Fintype

instance (I : Input V S) : DecidableEq (Node I) := Classical.typeDecidableEq _

inductive Arc (I : Input V S) where
  | stem
  | original (v : V)
  | ghost (v : (Transfer I))
  | terminal (s : (Repeated I))
  deriving Fintype

instance (I : Input V S) : DecidableEq (Arc I) := Classical.typeDecidableEq _

def leafTarget (s : S) : Node I :=
  if h : 2 ≤ (multiplicity I) s then .joint ⟨s, h⟩ else .tip s

def target (v : V) : Node I :=
  if h : I.event v = .leaf then (leafTarget I) (I.species v) else .inner ⟨v, h⟩

def attachment (v : V) : Node I :=
  if h : v = I.root ∨ I.crossed v = true then .crown
  else .inner ⟨I.parent v, (parent_internal I) (fun hv => h (Or.inl hv))⟩

def tail : Arc I → Node I
  | .stem => .plant
  | .original v => (attachment I) v
  | .ghost t => .inner ⟨I.parent t.val, (parent_internal I) ((transferred_ne_root I) t.property)⟩
  | .terminal s => .joint s

def head : Arc I → Node I
  | .stem => .crown
  | .original v => (target I) v
  | .ghost t => (leafTarget I) (I.species ((ghostLeaf I) t))
  | .terminal s => .tip s.val

def Edge (u v : Node I) : Prop := ∃ a : Arc I, (tail I) a = u ∧ (head I) a = v

def Reach (u v : Node I) : Prop := Relation.ReflTransGen (Edge I) u v

def indegree (v : Node I) : ℕ := Fintype.card {a : Arc I // (head I) a = v}

def outdegree (v : Node I) : ℕ := Fintype.card {a : Arc I // (tail I) a = v}

def maxDepth : ℕ := (univ : Finset V).sup I.depth

def rank : Node I → ℕ
  | .plant => 0
  | .crown => 1
  | .inner v => I.depth v.val + 2
  | .joint _ => (maxDepth I) + 3
  | .tip _ => (maxDepth I) + 4

def occurrenceArc : (Occurrence I) → Arc I
  | .inl v => .original v.val
  | .inr t => .ghost t

def reticulation : ℕ := ∑ s : S, ((multiplicity I) s - 1)

def graphReticulation : ℕ := ∑ s : (Repeated I), ((indegree I) (.joint s) - 1)

structure NetworkValid : Prop where
  species_count : 2 ≤ Fintype.card S
  acyclic : ∀ v, ¬ Relation.TransGen (Edge I) v v
  reachable : ∀ v, (Reach I) .plant v
  planted_in : (indegree I) .plant = 0
  planted_out : (outdegree I) .plant = 1
  crown_in : (indegree I) .crown = 1
  crown_out : 2 ≤ (outdegree I) .crown
  inner_in : ∀ v : (Inner I), (indegree I) (.inner v) = 1
  inner_out : ∀ v : (Inner I), 2 ≤ (outdegree I) (.inner v)
  joint_in : ∀ s : (Repeated I), 2 ≤ (indegree I) (.joint s)
  joint_out : ∀ s : (Repeated I), (outdegree I) (.joint s) = 1
  tip_in : ∀ s, (indegree I) (.tip s) = 1
  tip_out : ∀ s, (outdegree I) (.tip s) = 0

abbrev Position := Sum (Node I) (Arc I)

def PEdge (p q : (Position I)) : Prop :=
  ∃ a : Arc I, (p = .inl ((tail I) a) ∧ q = .inr a) ∨
    (p = .inr a ∧ q = .inl ((head I) a))

def PReach (p q : (Position I)) : Prop := Relation.ReflTransGen (PEdge I) p q

def phead : (Position I) → Node I
  | .inl v => v
  | .inr a => (head I) a

def pRank : (Position I) → ℕ
  | .inl v => 2 * (rank I) v
  | .inr a => (rank I) ((tail I) a) + (rank I) ((head I) a)

def place (v : V) : (Position I) :=
  if hl : I.event v = .leaf then .inl (.tip (I.species v))
  else if I.event v = .speciation then .inl (.inner ⟨v, hl⟩)
  else .inr (.original v)

def Fork (z x y : Node I) : Prop :=
  ∃ a b : Arc I, (tail I) a = z ∧ (tail I) b = z ∧ (head I) a ≠ (head I) b ∧
    (Reach I) ((head I) a) x ∧ (Reach I) ((head I) b) y

def geneTime (v : V) : ℚ :=
  if I.event v = .leaf then 2 * ((maxDepth I) : ℚ) + 5 else 2 * (I.depth v : ℚ) + 2

def nodeTime : Node I → ℚ
  | .plant => -1
  | .crown => 0
  | .inner v => 2 * (I.depth v.val : ℚ) + 2 +
      if I.event v.val = .speciation then 0 else 1/2
  | .joint _ => 2 * ((maxDepth I) : ℚ) + 4
  | .tip _ => 2 * ((maxDepth I) : ℚ) + 5

def Inside (a : Arc I) (t : ℚ) : Prop := (nodeTime I) ((tail I) a) < t ∧ t < (nodeTime I) ((head I) a)

structure ReconciliationValid : Prop where
  leaves : ∀ v : (Leaf I), (place I) v.val = .inl (.tip (I.species v.val))
  speciations : ∀ u, I.event u = .speciation →
    ∃ v w, (VEdge I) u v ∧ (VEdge I) u w ∧
      (Fork I) ((phead I) ((place I) u)) ((phead I) ((place I) v)) ((phead I) ((place I) w))
  arcs : ∀ v, I.event v ≠ .leaf → I.event v ≠ .speciation → (place I) v = .inr (.original v)
  ancestry : ∀ u v, Relation.TransGen (VEdge I) u v →
    (PReach I) ((place I) u) ((place I) v) ∧ (place I) u ≠ (place I) v
  transfers : ∀ v : (Transfer I),
    ¬ (PReach I) ((place I) (I.parent v.val)) ((place I) v.val) ∧
    ¬ (PReach I) ((place I) v.val) ((place I) (I.parent v.val))
  species_dates : ∀ a, (nodeTime I) ((tail I) a) < (nodeTime I) ((head I) a)
  gene_dates : ∀ u v, v ≠ I.root → I.parent v = u → (geneTime I) u < (geneTime I) v
  spec_dates : ∀ v, I.event v = .speciation → (geneTime I) v = (nodeTime I) ((phead I) ((place I) v))
  leaf_dates : ∀ v : (Leaf I), (geneTime I) v.val = (nodeTime I) (.tip (I.species v.val))
  arc_dates : ∀ v, I.event v ≠ .leaf → I.event v ≠ .speciation → (Inside I) (.original v) ((geneTime I) v)
  landing_dates : ∀ v : (Transfer I),
    (Inside I) (.original (I.parent v.val)) ((geneTime I) (I.parent v.val)) ∧
    (Inside I) (.original v.val) ((geneTime I) (I.parent v.val))

end
end GhostTransfer
