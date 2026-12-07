module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace GusfieldNamedPaths

structure EdgeTree (E : Type) where
  vertexCount : ℕ
  graph : SimpleGraph (Fin vertexCount)
  tree : graph.IsTree
  edge : E ≃ ↥graph.edgeSet

def Between {E : Type} [DecidableEq E] (t : EdgeTree E)
    (u v : Fin t.vertexCount) (S : Finset E) : Prop :=
  ∃ p : t.graph.Walk u v, p.IsPath ∧
    ∀ e, e ∈ S ↔ (t.edge e).val ∈ p.edges

def IsPathSet {E : Type} [DecidableEq E] (t : EdgeTree E) (S : Finset E) : Prop :=
  ∃ u v, Between t u v S

def Incident {E : Type} (t : EdgeTree E) (e : E) (v : Fin t.vertexCount) : Prop :=
  ∃ u, (t.edge e).val = s(v, u)

def Touches {E : Type} (t : EdgeTree E) (e : E) (u v : Fin t.vertexCount) : Prop :=
  (t.edge e).val = s(u, v)

structure Observation (n m : ℕ) where
  left : Fin n
  right : Fin n
  distinct : left ≠ right
  events : Finset (Fin m)

abbrev Row (n m : ℕ) := Fin m ⊕ (Fin n × Bool)

def marker {n m : ℕ} (i : Fin n) (arm : Bool) : Row n m :=
  Sum.inr (i, arm)

def originalRow {n m : ℕ} : Fin m ↪ Row n m :=
  ⟨Sum.inl, Sum.inl_injective⟩

def augmented {n m : ℕ} (o : Observation n m) (a b : Bool) : Finset (Row n m) :=
  insert (marker o.left a) (insert (marker o.right b) (o.events.map originalRow))

def encode {n m : ℕ} (observations : List (Observation n m)) : List (Finset (Row n m)) :=
  (List.ofFn fun i : Fin n => {marker i false, marker i true}) ++
    observations.flatMap fun o =>
      [augmented o false false, augmented o true false, augmented o false true]

def NamedWitness {n m : ℕ} (observations : List (Observation n m)) (t : EdgeTree (Fin m))
    (locate : Fin n → Fin t.vertexCount) : Prop :=
  ∀ o ∈ observations, Between t (locate o.left) (locate o.right) o.events

def GraphWitness {n m : ℕ} (observations : List (Observation n m))
    (t : EdgeTree (Row n m)) : Prop :=
  ∀ s ∈ encode observations, IsPathSet t s

noncomputable def characterAt {m : ℕ} (t : EdgeTree (Fin m))
    (root v : Fin t.vertexCount) (event : Fin m) : Bool := by
  classical
  exact decide (∃ p : t.graph.Walk root v, p.IsPath ∧ (t.edge event).val ∈ p.edges)

end GusfieldNamedPaths
