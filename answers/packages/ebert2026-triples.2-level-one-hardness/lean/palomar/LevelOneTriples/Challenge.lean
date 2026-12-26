module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

inductive Taxon where
  | a
  | b
  | bottom
  | sentinel
  | dummy (index : Nat)
  | master («variable» : Nat) (negated : Bool)
  | occurrence (constraint : Nat) (position : Fin 3)
  deriving DecidableEq

inductive Vertex where
  | leaf (taxon : Taxon)
  | internal (index : Nat)
  deriving DecidableEq

structure Network where
  vertices : Finset Vertex
  arcs : Finset (Vertex × Vertex)
  root : Vertex

def Arc (G : Network) (u v : Vertex) : Prop := (u, v) ∈ G.arcs

def Reach (G : Network) := Relation.ReflTransGen (Arc G)

def Descendant (G : Network) (u v : Vertex) : Prop := u ≠ v ∧ Reach G v u

def Network.indeg (G : Network) (u : Vertex) : Nat :=
  (G.arcs.filter (fun edge => edge.2 = u)).card

def Network.outdeg (G : Network) (u : Vertex) : Nat :=
  (G.arcs.filter (fun edge => edge.1 = u)).card

def Reticulation (G : Network) (u : Vertex) : Prop :=
  u ∈ G.vertices ∧ 1 < G.indeg u

def Rooted (G : Network) (taxa : Finset Taxon) : Prop :=
  G.root ∈ G.vertices ∧ G.indeg G.root = 0 ∧
  (∀ u v, Arc G u v → u ∈ G.vertices ∧ v ∈ G.vertices ∧ ¬ Reach G v u) ∧
  (∀ u ∈ G.vertices, Reach G G.root u) ∧
  (∀ x, Vertex.leaf x ∈ G.vertices ↔ x ∈ taxa) ∧
  (∀ x ∈ taxa, G.outdeg (.leaf x) = 0) ∧
  (∀ i, Vertex.internal i ∈ G.vertices → 0 < G.outdeg (.internal i)) ∧
  (∀ u ∈ G.vertices, G.indeg u ≤ 1 → G.outdeg u ≠ 1)

def SemiBinary (G : Network) (taxa : Finset Taxon) : Prop :=
  Rooted G taxa ∧ ∀ u, Reticulation G u → G.indeg u = 2 ∧ G.outdeg u = 1

def Binary (G : Network) (taxa : Finset Taxon) : Prop :=
  SemiBinary G taxa ∧
  ∀ u ∈ G.vertices, 0 < G.outdeg u → G.indeg u ≤ 1 → G.outdeg u = 2

def Normal (G : Network) : Prop :=
  (∀ u ∈ G.vertices, 0 < G.outdeg u → ∃ v, Arc G u v ∧ G.indeg v = 1) ∧
  (∀ u v, Arc G u v → ¬ ∃ w, Arc G u w ∧ w ≠ v ∧ Reach G w v)

def OneReticulation (G : Network) : Prop := ∃! u, Reticulation G u

def DegreeBoundedTree (G : Network) (taxa : Finset Taxon) (degree : Nat) : Prop :=
  Rooted G taxa ∧ ∀ u ∈ G.vertices, G.indeg u ≤ 1 ∧ G.outdeg u ≤ degree

def cyclicPairs (C : List Vertex) : List (Vertex × Vertex) :=
  C.zip (C.drop 1 ++ C.take 1)

def IsCycle (G : Network) (C : List Vertex) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧
  ∀ edge ∈ cyclicPairs C, Arc G edge.1 edge.2 ∨ Arc G edge.2 edge.1

def cycleEdges (C : List Vertex) : Finset (Vertex × Vertex) :=
  ((cyclicPairs C).flatMap (fun edge => [edge, (edge.2, edge.1)])).toFinset

/-- On semi-binary rooted networks the cycle condition is equivalent to
    having at most one reticulation in every undirected biconnected block. -/
def LevelOne (G : Network) : Prop :=
  ∀ C D, IsCycle G C → IsCycle G D → cycleEdges C ≠ cycleEdges D →
    (C.toFinset ∩ D.toFinset).card ≤ 1

def Lca (G : Network) (u v w : Vertex) : Prop :=
  w ∈ G.vertices ∧ Reach G w u ∧ Reach G w v ∧
  ∀ t ∈ G.vertices, Reach G t u → Reach G t v → Reach G t w

structure Triple where
  close₁ : Taxon
  close₂ : Taxon
  outgroup : Taxon
  deriving DecidableEq

def Displays (G : Network) (q : Triple) : Prop :=
  q.close₁ ≠ q.close₂ ∧ q.close₁ ≠ q.outgroup ∧ q.close₂ ≠ q.outgroup ∧
  ∃ u v,
    Lca G (.leaf q.close₁) (.leaf q.close₂) u ∧
    Lca G (.leaf q.close₁) (.leaf q.outgroup) v ∧
    Lca G (.leaf q.close₂) (.leaf q.outgroup) v ∧ Descendant G u v

structure Instance where
  taxa : Finset Taxon
  required : Finset Triple
  forbidden : Finset Triple

def Agrees (G : Network) (I : Instance) : Prop :=
  (∀ t ∈ I.required, Displays G t) ∧ (∀ t ∈ I.forbidden, ¬ Displays G t)

abbrev Clause := Nat × Nat × Nat

def Valid (n : Nat) (clauses : List Clause) : Prop :=
  0 < n ∧ ∀ q ∈ clauses, q.1 < n ∧ q.2.1 < n ∧ q.2.2 < n ∧
    q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2

def Satisfiable (clauses : List Clause) : Prop :=
  ∃ g : Nat → Bool, ∀ q ∈ clauses, ¬ (g q.1 = g q.2.1 ∧ g q.2.1 = g q.2.2)

inductive Ref where
  | «variable» (index : Nat) (negated : Bool)
  | constant (value : Bool)
  deriving DecidableEq

abbrev Constraint := Fin 3 → Ref

def row (x y z : Ref) : Constraint := fun i =>
  if i.val = 0 then x else if i.val = 1 then y else z

def constraints (n : Nat) (clauses : List Clause) : List Constraint :=
  ((List.range n).flatMap fun i =>
    [row (.«variable» i false) (.«variable» i true) (.constant false),
     row (.«variable» i false) (.«variable» i true) (.constant true)]) ++
  clauses.map (fun q => row (.«variable» q.1 false) (.«variable» q.2.1 false) (.«variable» q.2.2 true))

def positions : List (Fin 3) := [0, 1, 2]

def booleanTaxa (n : Nat) (count : Nat) : List Taxon :=
  ((List.range n).flatMap fun i => [Taxon.master i false, .master i true]) ++
  ((List.range count).flatMap fun i => positions.map (Taxon.occurrence i))

def ties (x : Taxon) (ref : Ref) : List Triple :=
  match ref with
  | .«variable» i b => [⟨.a, x, .master i b⟩, ⟨.b, x, .master i b⟩]
  | .constant false => [⟨.b, x, .a⟩]
  | .constant true => [⟨.a, x, .b⟩]

def booleanForbiddens (source : List Constraint) : List Triple :=
  ((List.range source.length).flatMap fun i =>
    [⟨.occurrence i 0, .occurrence i 1, .occurrence i 2⟩]) ++
  (source.zipIdx.flatMap fun entry =>
    positions.flatMap fun p => ties (.occurrence entry.2 p) (entry.1 p))

def anchorRequired : List Triple := [⟨.sentinel, .a, .b⟩, ⟨.a, .bottom, .sentinel⟩]

def anchorForbidden : List Triple :=
  [⟨.a, .b, .bottom⟩, ⟨.a, .bottom, .b⟩, ⟨.b, .bottom, .a⟩]

def onArms (x : Taxon) : List Triple :=
  [⟨.a, .b, x⟩, ⟨.a, .bottom, x⟩, ⟨.b, .bottom, x⟩, ⟨.bottom, x, .a⟩]

def levelOneInstance (n : Nat) (clauses : List Clause) : Instance :=
  let source := constraints n clauses
  let others := booleanTaxa n source.length
  ⟨([Taxon.a, .b, .bottom, .sentinel] ++ others).toFinset,
    anchorRequired.toFinset,
    (anchorForbidden ++ others.flatMap onArms ++ booleanForbiddens source).toFinset⟩

def treeInstance (degree n : Nat) (clauses : List Clause) : Instance :=
  let source := constraints n clauses
  let others := booleanTaxa n source.length
  let dummies := (List.range (degree - 2)).map Taxon.dummy
  let anchors := [Taxon.a, .b] ++ dummies
  let taxa := anchors ++ others
  let apart := anchors.flatMap fun i => anchors.flatMap fun j =>
    (taxa.filter fun x => i != j && x != i && x != j).map (fun x : Taxon => (⟨i, j, x⟩ : Triple))
  let exclude := dummies.flatMap fun h => others.map (fun x => (⟨h, x, .a⟩ : Triple))
  ⟨taxa.toFinset, ∅, (apart ++ exclude ++ booleanForbiddens source).toFinset⟩

end LevelOneTriples

namespace LevelOneTriplesChallenge

open LevelOneTriples

/-- The level-one reduction uses the source's LCA triple test. -/
theorem level_one_reduction_correct (n : Nat) (clauses : List Clause)
    (h : Valid n clauses) :
    Satisfiable clauses ↔
      ∃ G, SemiBinary G (levelOneInstance n clauses).taxa ∧ LevelOne G ∧
        Agrees G (levelOneInstance n clauses) := by
  sorry

/-- Satisfying instances admit a normal binary witness with one reticulation. -/
theorem normal_one_reticulation_reduction_correct (n : Nat) (clauses : List Clause)
    (h : Valid n clauses) :
    Satisfiable clauses ↔
      ∃ G, Binary G (levelOneInstance n clauses).taxa ∧ Normal G ∧ OneReticulation G ∧
        Agrees G (levelOneInstance n clauses) := by
  sorry

/-- At level zero every fixed maximum outdegree admits the same Boolean reduction. -/
theorem bounded_tree_reduction_correct (degree n : Nat) (clauses : List Clause)
    (hd : 2 ≤ degree) (h : Valid n clauses) :
    Satisfiable clauses ↔
      ∃ G, DegreeBoundedTree G (treeInstance degree n clauses).taxa degree ∧
        Agrees G (treeInstance degree n clauses) := by
  sorry

end LevelOneTriplesChallenge
