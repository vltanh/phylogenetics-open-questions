import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace TripleObjectiveChallenge

abbrev Pair (X : Type) := Finset X

def pair {X : Type} [DecidableEq X] (x y : X) : Pair X := {x,y}

def leafPairs (X : Type) [Fintype X] [DecidableEq X] : Finset (Pair X) :=
  Finset.univ.powersetCard 2

structure Triple (X : Type) where
  x : X
  y : X
  z : X
  deriving DecidableEq

def Triple.valid {X : Type} (t : Triple X) : Prop :=
  t.x ≠ t.y ∧ t.x ≠ t.z ∧ t.y ≠ t.z

structure Network (X : Type) where
  vertices : ℕ
  arc : Fin vertices → Fin vertices → Prop
  leaf : X → Fin vertices
  leafInjective : Function.Injective leaf

def Network.below {X : Type} (G : Network X) (v u : Fin G.vertices) : Prop :=
  Relation.ReflTransGen G.arc u v

def Network.valid {X : Type} (G : Network X) : Prop :=
  (∀ u v, G.arc u v → ¬ G.below u v) ∧
  (∃! root, ∀ v, ¬ G.arc v root) ∧
  (∀ v, (∀ u, ¬ G.arc v u) ↔ ∃ x, G.leaf x = v) ∧
  (∀ v, (∃! u, G.arc v u) → ∃ p q, p ≠ q ∧ G.arc p v ∧ G.arc q v)

def Network.common {X : Type} (G : Network X) (p : Pair X) (v : Fin G.vertices) : Prop :=
  ∀ x ∈ p, G.below (G.leaf x) v

def Network.minimalCommon {X : Type} (G : Network X) (p : Pair X) (v : Fin G.vertices) : Prop :=
  G.common p v ∧ ∀ u, G.common p u → G.below u v → u = v

def Network.uniqueAt {X : Type} (G : Network X) (p : Pair X) (v : Fin G.vertices) : Prop :=
  G.minimalCommon p v ∧ ∀ u, G.minimalCommon p u → u = v

def Network.displays {X : Type} [DecidableEq X]
    (G : Network X) (anchored : Bool) (t : Triple X) : Prop :=
  t.valid ∧ ∃ v u,
    G.uniqueAt (pair t.x t.y) v ∧ G.uniqueAt (pair t.x t.z) u ∧
    G.below v u ∧ v ≠ u ∧ (anchored = true ∨ G.uniqueAt (pair t.y t.z) u)

noncomputable def Network.uniquePairs {X : Type} [Fintype X] [DecidableEq X]
    (G : Network X) : Finset (Pair X) := by
  classical
  exact (leafPairs X).filter (fun p => ∃ v, G.uniqueAt p v)

structure ClusterModel (X : Type) where
  active : Finset (Pair X)
  descendants : Pair X → Finset X

def ClusterModel.valid {X : Type} [Fintype X] [DecidableEq X] (C : ClusterModel X) : Prop :=
  C.active ⊆ leafPairs X ∧
  (∀ p ∈ C.active, p ⊆ C.descendants p) ∧
  (∀ p ∈ C.active, ∀ q ∈ C.active, p ⊆ C.descendants q →
    C.descendants p ⊆ C.descendants q)

def ClusterModel.compares {X : Type} [DecidableEq X] (C : ClusterModel X)
    (p q : Pair X) : Prop :=
  p ∈ C.active ∧ q ∈ C.active ∧ p ⊆ C.descendants q

def ClusterModel.displays {X : Type} [DecidableEq X]
    (C : ClusterModel X) (anchored : Bool) (t : Triple X) : Prop :=
  let p := pair t.x t.y
  let q := pair t.x t.z
  let r := pair t.y t.z
  t.valid ∧ C.compares p q ∧ ¬ C.compares q p ∧
    (anchored = true ∨ (C.compares q r ∧ C.compares r q))

def DisplayRelation {X : Type} [DecidableEq X] (G : Network X) (anchored : Bool)
    (x : X) (i j : {v : X // v ≠ x}) : Prop :=
  G.displays anchored ⟨x,i.val,j.val⟩

def Acyclic {V : Type} (A : V → V → Prop) : Prop :=
  ∀ v, ¬ Relation.TransGen A v v

noncomputable def score {X : Type} [DecidableEq X] (G : Network X)
    (anchored : Bool) (R : Finset (Triple X)) : ℕ := by
  classical
  exact (R.filter (G.displays anchored)).card

def RootedRequests {X : Type} [DecidableEq X] (x : X)
    (arcs : Finset ({v : X // v ≠ x} × {v : X // v ≠ x})) : Finset (Triple X) :=
  arcs.image fun e => ⟨x,e.1.val,e.2.val⟩

def Dominates (u v : ℕ × ℕ) : Prop :=
  v.1 ≤ u.1 ∧ u.2 ≤ v.2 ∧ u ≠ v

def Nondominated (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Prop :=
  p ∈ S ∧ ∀ q ∈ S, ¬ Dominates q p


/-- Well-defined LCAs induce a closed cluster model and preserve display. -/
theorem network_to_cluster (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (G : Network X) (valid : G.valid) :
    ∃ C : ClusterModel X, C.valid ∧ C.active = G.uniquePairs ∧
      (∀ p ∈ C.active, ∀ v, G.uniqueAt p v →
        ∀ x, x ∈ C.descendants p ↔ G.below (G.leaf x) v) ∧
      ∀ a t, G.displays a t ↔ C.displays a t := by
  sorry

/-- Closed clusters give a polynomial-size network with exactly the active LCAs. -/
theorem cluster_to_network (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (C : ClusterModel X) (valid : C.valid) :
    ∃ G : Network X, G.valid ∧ G.uniquePairs = C.active ∧
      G.vertices ≤ Fintype.card X + C.active.card + 2 * (leafPairs X \ C.active).card + 1 ∧
      ∀ a t, G.displays a t ↔ C.displays a t := by
  sorry

/-- Ordinary common-close-leaf comparisons are exactly acyclic relations. -/
theorem rooted_anchor (X : Type) [Fintype X] [DecidableEq X] (x : X)
    (A : {v : X // v ≠ x} → {v : X // v ≠ x} → Prop) :
    Acyclic A ↔ ∃ G : Network X, G.valid ∧
      ∀ i j, DisplayRelation G false x i j ↔ A i j := by
  sorry

/-- Fixed-anchor comparisons are exactly strict partial orders. -/
theorem anchored_anchor (X : Type) [Fintype X] [DecidableEq X] (x : X)
    (A : {v : X // v ≠ x} → {v : X // v ≠ x} → Prop) :
    (Irreflexive A ∧ Transitive A) ↔ ∃ G : Network X, G.valid ∧
      ∀ i j, DisplayRelation G true x i j ↔ A i j := by
  sorry

/-- Preservation of the required-only score in the hardness reduction. -/
theorem score_reduction (X : Type) [Fintype X] [DecidableEq X] (x : X)
    (arcs : Finset ({v : X // v ≠ x} × {v : X // v ≠ x}))
    (loopless : ∀ e ∈ arcs, e.1 ≠ e.2) (anchored : Bool) (k : ℕ) :
    (∃ G : Network X, G.valid ∧ k ≤ score G anchored (RootedRequests x arcs)) ↔
    (∃ B ⊆ arcs, k ≤ B.card ∧ Acyclic (fun i j => (i,j) ∈ B)) := by
  sorry

/-- An exact optimum at a Pareto point's forbidden count recovers the point. -/
theorem cap_finds_pareto (S : Finset (ℕ × ℕ)) (p q : ℕ × ℕ)
    (pareto : Nondominated S p) (hq : q ∈ S) (cap : q.2 ≤ p.2)
    (maximal : ∀ r ∈ S, r.2 ≤ p.2 → r.1 ≤ q.1) :
    q = p := by
  sorry

end TripleObjectiveChallenge
