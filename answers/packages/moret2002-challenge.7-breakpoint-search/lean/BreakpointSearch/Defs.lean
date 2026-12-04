import Mathlib

namespace BreakpointSearch

open scoped BigOperators

abbrev Signed := ℕ × Bool
abbrev Adjacency := Finset Signed

def ValidWord (markers : Finset ℕ) (word : List Signed) : Prop :=
  (word.map Prod.fst).Nodup ∧ (word.map Prod.fst).toFinset = markers

def Flip (a : Signed) : Signed := (a.1, !a.2)

def Adj (w : List Signed) : Finset Adjacency :=
  ((w.zip (w.tail ++ w.take 1)).map fun p => {Flip p.1, p.2}).toFinset

def BDistance (w z : List Signed) : ℕ := (Adj w \ Adj z).card

def Delete (a : ℕ) (w : List Signed) : List Signed :=
  w.filter (fun x => x.1 != a)

def Lift (a b : Signed) (w : List Signed) : List Signed :=
  w.flatMap fun x =>
    if x = a then [a,b] else if x = Flip a then [Flip b,Flip a] else [x]

structure DiscreteMetric (V : Type*) where
  distance : V → V → ℕ
  diagonal : ∀ v, distance v v = 0
  symmetry : ∀ v w, distance v w = distance w v
  triangle : ∀ u v w, distance u w ≤ distance u v + distance v w
  positive : ∀ v w, v ≠ w → 2 ≤ distance v w

variable {V : Type*} [DecidableEq V]

abbrev Edges (V : Type*) := Finset (V × V)

def HasEdge (E : Edges V) (a b : V) : Prop := (a,b) ∈ E ∨ (b,a) ∈ E

def EdgePath (E : Edges V) (a b : V) : Prop :=
  Relation.ReflTransGen (HasEdge E) a b

structure Network (V : Type*) [DecidableEq V] where
  vertices : Finset V
  edges : Edges V

def IsTree (T : Network V) : Prop :=
  T.vertices.Nonempty ∧
  (∀ e ∈ T.edges, e.1 ∈ T.vertices ∧ e.2 ∈ T.vertices ∧ e.1 ≠ e.2 ∧
    (e.2,e.1) ∉ T.edges) ∧
  (∀ a ∈ T.vertices, ∀ b ∈ T.vertices, EdgePath T.edges a b) ∧
  T.edges.card + 1 = T.vertices.card

def IsSteinerTree (R S : Finset V) (T : Network V) : Prop :=
  IsTree T ∧ R ⊆ T.vertices ∧ T.vertices ⊆ S

def Weight (d : DiscreteMetric V) (T : Network V) : ℕ :=
  ∑ e ∈ T.edges, d.distance e.1 e.2

noncomputable def Optimum (d : DiscreteMetric V) (R S : Finset V) : ℕ :=
  sInf {u | ∃ T : Network V, IsSteinerTree R S T ∧ Weight d T = u}

noncomputable def MST (d : DiscreteMetric V) (R : Finset V) : ℕ := Optimum d R R

noncomputable def Excess (d : DiscreteMetric V) (R : Finset V) : ℕ :=
  MST d R - 2 * (R.card - 1)

def CloseEdge (d : DiscreteMetric V) (R : Finset V) (a b : V) : Prop :=
  a ∈ R ∧ b ∈ R ∧ d.distance a b = 2

def ClosePath (d : DiscreteMetric V) (R : Finset V) (a b : V) : Prop :=
  Relation.ReflTransGen (CloseEdge d R) a b

structure TerminalComponents (d : DiscreteMetric V) (R : Finset V) (c : ℕ) where
  group : R → Fin c
  surjective : Function.Surjective group
  exact : ∀ a b : R, group a = group b ↔ ClosePath d R a.val b.val

def ComponentForest (d : DiscreteMetric V) (R : Finset V) (F : Edges V) : Prop :=
  (∀ e ∈ F, CloseEdge d R e.1 e.2 ∧ (e.2,e.1) ∉ F) ∧
  (∀ e ∈ F, ¬ EdgePath (F.erase e) e.1 e.2) ∧
  ∀ a ∈ R, ∀ b ∈ R, EdgePath F a b ↔ ClosePath d R a b

noncomputable def Candidates (d : DiscreteMetric V) [Fintype V]
    (R : Finset V) (radius : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∃ t ∈ R, d.distance v t ≤ radius)

end BreakpointSearch
