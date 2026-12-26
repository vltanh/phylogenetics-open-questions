import Mathlib

set_option autoImplicit false

namespace QuartetRepair

structure Phylo (V X : Type) where
  graph : SimpleGraph V
  leaf : X ↪ V

variable {V W X : Type}

def Pendant (G : SimpleGraph V) (v : V) : Prop := ∃! w, G.Adj v w

def Branching (G : SimpleGraph V) (v : V) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c

def Phylo.Valid (T : Phylo V X) : Prop :=
  T.graph.IsTree ∧
    (∀ v, Pendant T.graph v ↔ ∃ x, T.leaf x = v) ∧
    ∀ v, ¬Pendant T.graph v → Branching T.graph v

def reachWithoutEdge (G : SimpleGraph V) (u v : V) : V → V → Prop :=
  Relation.ReflTransGen (fun a b =>
    G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u)))

def reachWithoutVertex (G : SimpleGraph V) (v a b : V) : Prop :=
  a ≠ v ∧ b ≠ v ∧ Relation.ReflTransGen (fun x y => G.Adj x y ∧ x ≠ v ∧ y ≠ v) a b

def edgeSide (T : Phylo V X) (u v : V) (x : X) : Prop :=
  reachWithoutEdge T.graph u v (T.leaf x) u

def internal (T : Phylo V X) (u v : V) : Prop :=
  T.graph.Adj u v ∧ ¬Pendant T.graph u ∧ ¬Pendant T.graph v

def splitDisplayed (S : Phylo W X) (side : X → Prop) : Prop :=
  ∃ u v, internal S u v ∧ ∀ x, edgeSide S u v x ↔ side x

/-- The first two leaf positions are one pair, and the next two the other. -/
abbrev Quartet (X : Type) := Fin 4 ↪ X

def displays (T : Phylo V X) (q : Quartet X) : Prop :=
  ∃ u v, internal T u v ∧
    edgeSide T u v (q 0) ∧ edgeSide T u v (q 1) ∧
    edgeSide T v u (q 2) ∧ edgeSide T v u (q 3)

/-- A displayed quartet whose central path is the given internal edge. -/
def privateAt (T : Phylo V X) (u v : V) (q : Quartet X) : Prop :=
  internal T u v ∧
    edgeSide T u v (q 0) ∧ edgeSide T u v (q 1) ∧
    edgeSide T v u (q 2) ∧ edgeSide T v u (q 3) ∧
    ¬reachWithoutVertex T.graph u (T.leaf (q 0)) (T.leaf (q 1)) ∧
    ¬reachWithoutVertex T.graph v (T.leaf (q 2)) (T.leaf (q 3))

def Quartet.support [DecidableEq X] (q : Quartet X) : Finset X :=
  Finset.univ.image q

def deletionChoice [DecidableEq X] (marked : Finset (Finset X))
    (choose : Finset X → X) : Prop :=
  ∀ s ∈ marked, choose s ∈ s

def survives [DecidableEq X] (marked : Finset (Finset X))
    (choose : Finset X → X) (q : Finset X) : Prop :=
  ∀ s ∈ marked, choose s ∉ q

def internalReach (G : SimpleGraph V) (L : Set V) (u v : V) : Prop :=
  u ∉ L ∧ v ∉ L ∧
    Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∉ L ∧ b ∉ L) u v

noncomputable def liftBag {V W : Type} [Fintype V] [DecidableEq W]
    (project : V → W) (bag : Finset W) : Finset V :=
  Finset.univ.filter (fun v => project v ∈ bag)

end QuartetRepair
