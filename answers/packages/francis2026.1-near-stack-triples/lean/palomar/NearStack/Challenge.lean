module

public import Mathlib

/-! Finite directed networks, with displayed rooted triples defined by switchings.
The conjectured domain permits near-stacks and excludes near-siblings. Two statements
use explicit finite witnesses, and the last states the leaf bound of the census. -/

set_option autoImplicit false

@[expose] public section

namespace NearStack

abbrev Arc := ℤ × ℤ
abbrev Triple := ℤ × ℤ × ℤ

structure Network where
  root : ℤ
  arcs : Finset Arc

def Network.nodes (N : Network) : Finset ℤ :=
  insert N.root ((N.arcs.image Prod.fst) ∪ (N.arcs.image Prod.snd))

def Network.inDegree (N : Network) (v : ℤ) : ℕ :=
  (N.arcs.filter fun e => e.2 = v).card

def Network.outDegree (N : Network) (v : ℤ) : ℕ :=
  (N.arcs.filter fun e => e.1 = v).card

def Network.leaves (N : Network) : Finset ℤ :=
  N.nodes.filter fun v => N.outDegree v = 0

def Network.retics (N : Network) : Finset ℤ :=
  N.nodes.filter fun v => N.inDegree v = 2

def rel (A : Finset Arc) (u v : ℤ) : Prop := (u, v) ∈ A

def Network.ReticChild (N : Network) (v : ℤ) : Prop :=
  ∃ w ∈ N.retics, rel N.arcs v w

def Network.Normal (N : Network) : Prop :=
  N.inDegree N.root = 0 ∧
  (N.outDegree N.root = 2 ∨ N.nodes = {N.root}) ∧
  (∀ v, ¬ Relation.TransGen (rel N.arcs) v v) ∧
  (∀ v ∈ N.nodes, v ≠ N.root →
    (N.inDegree v = 1 ∧ (N.outDegree v = 0 ∨ N.outDegree v = 2)) ∨
      (N.inDegree v = 2 ∧ N.outDegree v = 1)) ∧
  (∀ v ∈ N.nodes, N.outDegree v ≠ 0 →
    ∃ w, rel N.arcs v w ∧ N.inDegree w = 1) ∧
  (∀ e ∈ N.arcs, ¬ Relation.TransGen (rel (N.arcs.erase e)) e.1 e.2)

def Network.NoNearSiblings (N : Network) : Prop :=
  ∀ p q u v, u ≠ v → N.inDegree p = 1 → N.outDegree p = 2 →
    N.inDegree q = 1 → N.outDegree q = 2 →
    u ∈ N.retics → v ∈ N.retics → rel N.arcs p u → rel N.arcs p q →
    ¬ rel N.arcs q v

def Network.Cherry (N : Network) (a b : ℤ) : Prop :=
  a ≠ b ∧ a ∈ N.leaves ∧ b ∈ N.leaves ∧ ∃ p, rel N.arcs p a ∧ rel N.arcs p b

def Network.OtherParent (N : Network) (a b g : ℤ) : Prop :=
  a ≠ b ∧ a ∈ N.leaves ∧ b ∈ N.leaves ∧
    ∃ p r, r ∈ N.retics ∧ rel N.arcs p a ∧ rel N.arcs r b ∧
      rel N.arcs p r ∧ rel N.arcs g r ∧ p ≠ g

def Network.ReticCherry (N : Network) (a b : ℤ) : Prop :=
  ∃ g, N.OtherParent a b g

def Network.Switching (N : Network) (A : Finset Arc) : Prop :=
  A ⊆ N.arcs ∧
    (∀ e ∈ N.arcs, N.inDegree e.2 ≠ 2 → e ∈ A) ∧
    (∀ v ∈ N.retics, (A.filter fun e => e.2 = v).card = 1)

def Network.HasTriple (N : Network) (a b c : ℤ) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a ∈ N.leaves ∧ b ∈ N.leaves ∧ c ∈ N.leaves ∧
    ∃ A v, N.Switching A ∧ Relation.ReflTransGen (rel A) v a ∧
      Relation.ReflTransGen (rel A) v b ∧ ¬ Relation.ReflTransGen (rel A) v c

def SameTriples (N M : Network) : Prop :=
  ∀ a b c, N.HasTriple a b c ↔ M.HasTriple a b c

noncomputable def Network.visible (N : Network) (v : ℤ) : Finset ℤ := by
  classical
  exact N.leaves.filter fun x => v ∈ N.nodes ∧
    (v = N.root ∨ v = x ∨ ¬ Relation.TransGen
        (rel (N.arcs.filter fun e => e.1 ≠ v ∧ e.2 ≠ v)) N.root x)

def WeakCandidate (N : Network) (a b : ℤ) (W : Finset ℤ) : Prop :=
  W.Nonempty ∧ W ⊆ N.leaves \ {a, b} ∧
    (∀ c ∈ W, ∀ x ∈ N.leaves \ (insert b W),
      N.HasTriple b c x ∧ ¬ N.HasTriple a c b) ∧
    (∀ c ∈ W, ∀ d ∈ W, c ≠ d → ¬ N.HasTriple b c d)

def FullCandidate (N : Network) (a b : ℤ) (W : Finset ℤ) : Prop :=
  let outside := N.leaves \ (insert a (insert b W))
  WeakCandidate N a b W ∧
    (∀ c ∈ W, ∀ x ∈ outside, N.HasTriple c x a ↔ N.HasTriple b x a) ∧
    (∀ x ∈ outside, ∀ y ∈ outside, x ≠ y → N.HasTriple b x y →
      ¬ N.HasTriple a x y → ∀ c ∈ W, N.HasTriple c x y) ∧
    (∀ c ∈ W, (∀ x ∈ outside, N.HasTriple a c x) →
      ∀ x ∈ outside, ¬ N.HasTriple a x c ∧ ¬ N.HasTriple a x b)

def Network.Isomorphic (N M : Network) : Prop :=
  ∃ f : ℤ → ℤ, Set.BijOn f ↑N.nodes ↑M.nodes ∧
    (∀ a ∈ N.leaves, f a = a) ∧
    ∀ u ∈ N.nodes, ∀ v ∈ N.nodes, rel N.arcs u v ↔ rel M.arcs (f u) (f v)

def Collision (N M : Network) : Prop :=
  N.Normal ∧ M.Normal ∧ N.NoNearSiblings ∧ M.NoNearSiblings ∧
    N.leaves = M.leaves ∧ SameTriples N M ∧ ¬ N.Isomorphic M

def witnessFive : Network :=
  ⟨-1, {(-1,-2), (-1,-3), (-2,1), (-2,-4), (-3,-4), (-3,-5),
    (-4,-7), (-5,0), (-5,-6), (-6,3), (-6,-8), (-7,2), (-7,-8), (-8,4)}⟩

def witnessSeven : Network :=
  ⟨-1, {(-1,-3), (-1,-8), (-2,1), (-2,-5), (-3,-4), (-3,-7),
    (-4,3), (-4,-6), (-5,2), (-5,-6), (-6,-11), (-7,0), (-7,-9), (-8,-2),
    (-8,-9), (-9,-10), (-10,5), (-10,-12), (-11,4), (-11,-12), (-12,6)}⟩

end NearStack

namespace NearStackChallenge

open NearStack

/-- Proposition 1. Two triple conditions recover the visibility set once the pair is known. -/
theorem weak_candidate_unique (N : Network) (hN : N.Normal) (a b g : ℤ)
    (h : N.OtherParent a b g) (W : Finset ℤ) :
    WeakCandidate N a b W ↔ W = N.visible g := by
  sorry

/-- The local combinatorial uniqueness used for the second attachment edge. -/
theorem eligible_head_unique (N : Network) (hN : N.Normal) (v w : ℤ)
    (hv : N.inDegree v = 1) (hw : N.inDegree w = 1)
    (hvchild : ¬ N.ReticChild v) (hwchild : ¬ N.ReticChild w)
    (hvisible : N.visible v = N.visible w) (hnonempty : (N.visible v).Nonempty) :
    v = w := by
  sorry

/-- A minimal counterexample pair shares no ordinary or oriented reticulated cherry. -/
theorem minimal_collision_has_no_shared_cherry (N M : Network) (h : Collision N M)
    (least : ∀ D E : Network, Collision D E → N.leaves.card ≤ D.leaves.card) :
    (∀ a b, ¬ N.Cherry a b ∧ ¬ M.Cherry a b) ∧
      (∀ a b, ¬ (N.ReticCherry a b ∧ M.ReticCherry a b)) := by
  sorry

/-- The five-condition test has a false positive on five leaves. -/
theorem witness_five_false_positive :
    witnessFive.Normal ∧ witnessFive.NoNearSiblings ∧ witnessFive.leaves.card = 5 ∧
      FullCandidate witnessFive 1 2 {4} ∧
      (∀ x ∈ witnessFive.leaves \ {1, 2}, witnessFive.HasTriple 1 2 x) ∧
      ¬ witnessFive.ReticCherry 1 2 := by
  sorry

/-- The seven-leaf witness has no ordinary cherry and the test misses both genuine pairs. -/
theorem witness_seven_misses_cherries :
    witnessSeven.Normal ∧ witnessSeven.NoNearSiblings ∧ witnessSeven.leaves.card = 7 ∧
      (∀ a b, ¬ witnessSeven.Cherry a b) ∧
      (∀ a b, witnessSeven.ReticCherry a b ↔ (a = 4 ∨ a = 5) ∧ b = 6) ∧
      (∀ a b, witnessSeven.ReticCherry a b → ∀ W, ¬ FullCandidate witnessSeven a b W) := by
  sorry

/-- The finite bound checked by the executable network census. -/
theorem no_small_collision (N M : Network) (hsize : N.leaves.card ≤ 10) :
    ¬ Collision N M := by
  sorry

end NearStackChallenge
