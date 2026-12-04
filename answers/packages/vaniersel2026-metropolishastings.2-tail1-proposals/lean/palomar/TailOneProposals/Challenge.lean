import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace TailOneProposalsChallenge

abbrev Arc := ℕ × ℕ
abbrev Descriptor := Arc × Arc

structure Network where
  n : ℕ
  arcs : Finset Arc

def Network.parents (N : Network) (v : ℕ) : Finset ℕ :=
  (Finset.range N.n).filter (fun u => (u,v) ∈ N.arcs)

def Network.children (N : Network) (v : ℕ) : Finset ℕ :=
  (Finset.range N.n).filter (fun u => (v,u) ∈ N.arcs)

def Network.degrees (N : Network) (v : ℕ) : ℕ × ℕ :=
  ((N.parents v).card, (N.children v).card)

def Network.valid (N : Network) : Prop :=
  (∀ e ∈ N.arcs, e.1 < N.n ∧ e.2 < N.n) ∧
  (∀ v, ¬ Relation.TransGen (fun u w => (u,w) ∈ N.arcs) v v) ∧
  (∃! root : ℕ, root < N.n ∧ N.degrees root = (0,1)) ∧
  (∀ v < N.n, N.degrees v ∈ ({(0,1),(1,0),(1,2),(2,1)} : Finset (ℕ × ℕ)))

def Incident (v : ℕ) (e : Arc) : Prop := e.1 = v ∨ e.2 = v

def Pruning (N : Network) (moving : Arc) (p c : ℕ) : Prop :=
  moving ∈ N.arcs ∧ N.degrees moving.1 = (1,2) ∧
  (p,moving.1) ∈ N.arcs ∧ (moving.1,c) ∈ N.arcs ∧ c ≠ moving.2

def Candidate (N : Network) (moving : Arc) (p c : ℕ) (target : Arc) : Prop :=
  target ∈ N.arcs ∧ target ≠ moving ∧ target ≠ (p,moving.1) ∧
  target ≠ (moving.1,c) ∧ target ≠ (p,c) ∧ (Incident p target ∨ Incident c target)

/-- The target-subdivided undirected edge relation after deleting the moving edge.
The fresh subdivision vertex is N.n. -/
def IntermediateArc (N : Network) (moving target : Arc) (u v : ℕ) : Prop :=
  ((u,v) ∈ N.arcs ∧ (u,v) ≠ moving ∧ (u,v) ≠ target) ∨
  (u = target.1 ∧ v = N.n) ∨ (u = N.n ∧ v = target.2)

def IntermediateAdjacent (N : Network) (moving target : Arc) (u v : ℕ) : Prop :=
  IntermediateArc N moving target u v ∨ IntermediateArc N moving target v u

def PublishedDistanceOne (N : Network) (moving target : Arc) : Prop :=
  ¬ IntermediateAdjacent N moving target moving.1 N.n ∧
  ∃ w, IntermediateAdjacent N moving target moving.1 w ∧
    IntermediateAdjacent N moving target w N.n

def prunedArcs (N : Network) (moving : Arc) (p c : ℕ) (target : Arc) : Finset Arc :=
  N.arcs \ {(p,moving.1),(moving.1,c),target}

def insertedArcs (moving : Arc) (p c : ℕ) (target : Arc) : Finset Arc :=
  {(p,c),(target.1,moving.1),(moving.1,target.2)}

def TailOne (N N' : Network) (m : Descriptor) : Prop :=
  ∃ p c, Pruning N m.1 p c ∧ Candidate N m.1 p c m.2 ∧
    let left := prunedArcs N m.1 p c m.2
    let right := insertedArcs m.1 p c m.2
    right.card = 3 ∧ Disjoint left right ∧
    N'.n = N.n ∧ N'.arcs = left ∪ right ∧ N'.valid ∧ N.arcs ≠ N'.arcs

structure Slots (N : Network) (moving : Arc) (p c : ℕ) where
  up : List Arc
  down : List Arc
  upNoDup : up.Nodup
  downNoDup : down.Nodup
  upBound : up.length ≤ 2
  downBound : down.length ≤ 2
  upMembership : ∀ f, f ∈ up ↔ f ∈ N.arcs ∧ Incident p f ∧ f ≠ (p,moving.1)
  downMembership : ∀ f, f ∈ down ↔ f ∈ N.arcs ∧ Incident c f ∧ f ≠ (moving.1,c)

def Slots.raw {N : Network} {moving : Arc} {p c : ℕ} (S : Slots N moving p c)
    (slot : Fin 4) : Option Arc :=
  if slot.val < 2 then S.up[slot.val]? else S.down[slot.val - 2]?

def Slots.decode {N : Network} {moving : Arc} {p c : ℕ} (S : Slots N moving p c)
    (slot : Fin 4) : Option Descriptor := do
  let f ← S.raw slot
  if f = (p,c) then none else some (moving,f)

noncomputable def descriptors (N N' : Network) : Finset Descriptor := by
  classical
  exact (N.arcs.product N.arcs).filter (TailOne N N')

def tree : Network := ⟨6, {(0,1),(1,2),(1,3),(2,4),(2,5)}⟩
def rotatedTree : Network := ⟨6, {(0,2),(2,1),(2,5),(1,4),(1,3)}⟩


/-- The distance in Janssen et al.'s delete/subdivide intermediate graph. -/
theorem distance_one_endpoints (N : Network) (valid : N.valid) (moving target : Arc)
    (p c : ℕ) (pruned : Pruning N moving p c) (ht : target ∈ N.arcs)
    (he : target ≠ moving) (hp : target ≠ (p,moving.1)) (hc : target ≠ (moving.1,c)) :
    PublishedDistanceOne N moving target ↔ Incident p target ∨ Incident c target := by
  sorry

/-- Each non-null valid descriptor has exactly one slot. -/
theorem slot_unique (N N' : Network) (valid : N.valid) (moving target : Arc)
    (p c : ℕ) (pruned : Pruning N moving p c) (S : Slots N moving p c)
    (good : TailOne N N' (moving,target)) :
    ∃! slot, S.decode slot = some (moving,target) := by
  sorry

/-- The unchanged moving arc and the suppressed source arc give the inverse. -/
theorem reverse_valid (N N' : Network) (valid : N.valid)
    (moving target : Arc) (p c : ℕ) (pruned : Pruning N moving p c)
    (good : TailOne N N' (moving,target)) :
    TailOne N' N (moving,(p,c)) ∧ Pruning N' moving target.1 target.2 := by
  sorry

/-- Sharp upper bound for all distinct fully labelled transition endpoints. -/
theorem multiplicity_two (N N' : Network) (valid : N.valid) :
    (descriptors N N').card ≤ 2 := by
  sorry

theorem sharp_three_leaf_tree :
    tree.valid ∧ rotatedTree.valid ∧
    descriptors tree rotatedTree = {((2,5),(0,1)),((1,3),(2,4))} := by
  sorry

/-- Summing the symmetric labelled kernel over two classes. -/
theorem quotient_mass (X : Type) [DecidableEq X] (U V : Finset X)
    (Q : X → X → ℝ) (forward backward : ℝ) (symm : ∀ x y, Q x y = Q y x)
    (rowU : ∀ x ∈ U, ∑ y ∈ V, Q x y = forward)
    (rowV : ∀ y ∈ V, ∑ x ∈ U, Q y x = backward) :
    (U.card : ℝ) * forward = V.card * backward := by
  sorry

end TailOneProposalsChallenge
