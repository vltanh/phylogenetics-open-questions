module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace DistanceSplit.Gate

open Finset

abbrev Six := Fin 6
abbrev MetricTable := Six → Six → ℝ
abbrev Coloring := Six → Bool

/-- Crossing colors encode the two parts of a taxon split. -/
def SplitTest (d : MetricTable) (c : Coloring) : Prop :=
  ∀ x y z w : Six, x ≠ y → z ≠ w → c x = c y → c z = c w → c x ≠ c z →
    d x y + d z w ≤ d x z + d y w ∧ d x z + d y w = d x w + d y z

/-- The target split is abcd | ef in that taxon order. -/
def target : Coloring := ![false,false,false,false,true,true]

def Compatible (c : Coloring) : Prop :=
  c 4 = c 5 ∨ (c 0 = c 1 ∧ c 1 = c 2 ∧ c 2 = c 3)

def Retained (d : MetricTable) : Prop :=
  SplitTest d target ∧ ∀ c, SplitTest d c → Compatible c

def δ (c : Coloring) (i j : Six) : ℕ := if c i = c j then 0 else 1

/-- Integer coefficients of the separating inequality, with all negative terms moved right. -/
def Left {K : Type*} [Add K] (d : Six → Six → K) : K :=
  let x := d 1 2 + d 1 3 + d 2 3 + d 4 5
  x + x + d 0 4 + d 0 5

def Right {K : Type*} [Add K] (d : Six → Six → K) : K :=
  let x := d 0 1 + d 0 2 + d 0 3
  x + x + d 1 4 + d 1 5 + d 2 4 + d 2 5 + d 3 4 + d 3 5

/-- An arbitrary finite collection of switched trees with nonnegative edge masses.
Mass includes the probability of the state. Paths list the successive children of
arcs on the path to the root, starting at the query vertex. -/
structure Forest (V S : Type*) where
  root : V
  leaf : Six → V
  parent : S → V → V
  path : S → V → List V
  mass : S → V → ℝ

def Valid {V S : Type*} (N : Forest V S) : Prop :=
  (∀ s, N.path s N.root = []) ∧
  (∀ s v, v ≠ N.root → N.path s v = v :: N.path s (N.parent s v)) ∧
  (∀ s v, 0 ≤ N.mass s v)

/-- A bridge has a common endpoint on the side away from the root in every switching.
Other arcs preserve the side. The orientation relative to ef can be arbitrary. -/
def Bridge {V S : Type*} (N : Forest V S) : Prop :=
  ∃ (side : V → Bool) (b : V), side N.root ≠ side b ∧
    (∀ i j, side (N.leaf i) = side (N.leaf j) ↔ target i = target j) ∧
    ∀ s v, v ≠ N.root → v ≠ b → side (N.parent s v) = side v

def cut {V S : Type*} [DecidableEq V] (N : Forest V S) (s : S) (v : V) : Coloring :=
  fun i => decide (v ∈ N.path s (N.leaf i))

noncomputable def distance {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    (N : Forest V S) : MetricTable :=
  fun i j => ∑ s, ∑ v, N.mass s v * δ (cut N s v) i j

abbrev Vertex := Fin 17
abbrev State := Fin 8

def pick (s : State) : Bool × Bool × Bool :=
  (s.val.testBit 0, s.val.testBit 1, s.val.testBit 2)

def par (s : State) : Vertex → Vertex :=
  ![0,0,0,1,1,3,4,if (pick s).1 then 2 else 5,7,if (pick s).2.1 then 8 else 6,
    if (pick s).2.2 then 8 else 6,3,2,5,4,9,10]

def taxon : Six → Vertex := ![11,12,13,14,15,16]

def ancestry (s : State) : ℕ → Vertex → List Vertex
  | 0, _ => []
  | n+1, v => if v = 0 then [] else v :: ancestry s n (par s v)

def path (s : State) := ancestry s 10

def lengths (zipped : Bool) : Vertex → ℕ :=
  if zipped then ![0,6,6,2,6,10,5,0,5,0,0,1,2,2,2,2,2]
  else ![0,6,6,2,6,10,5,1,4,1,1,1,2,2,2,1,1]

noncomputable def witness (zipped : Bool) : Forest Vertex State :=
  ⟨0,taxon,par,path,fun _ v => (lengths zipped v : ℝ) / 8⟩

def children (u : Vertex) : List Vertex :=
  (List.finRange 17).filter (fun v => decide (v ≠ 0 ∧ ∃ s, par s v = u))

def Hybrid (v : Vertex) : Prop := v = 7 ∨ v = 9 ∨ v = 10

instance (v : Vertex) : Decidable (Hybrid v) := by
  unfold Hybrid
  infer_instance

def parents (v : Vertex) : List Vertex :=
  (List.finRange 17).filter (fun u => decide (v ≠ 0 ∧ ∃ s, par s v = u))

def tab : Six → Six → ℕ :=
  ![![0,17,13,11,18,18],![17,0,28,22,24,24],![13,28,0,22,24,24],
    ![11,22,22,0,18,18],![18,24,24,18,0,18],![18,24,24,18,18,0]]

noncomputable def metric : MetricTable := fun i j => tab i j

/-- Distinct arcs on the core, with parents before children. -/
def core : List (Vertex × Vertex) :=
  [(0,1),(0,2),(1,3),(1,4),(3,5),(4,6),(5,7),(2,7),
   (7,8),(8,9),(6,9),(8,10),(6,10)]

def cycles : List (List Vertex) :=
  [[0,1,3,5,7,2],[1,3,5,7,8,9,6,4],[6,9,8,10]]

def steps (vs : List Vertex) : List (Vertex × Vertex) :=
  vs.zip (vs.drop 1 ++ vs.take 1)

def Near (d e : MetricTable) (r : ℝ) : Prop :=
  ∀ i j, |d i j - e i j| ≤ r

def total (zipped : Bool) (i j : Six) : ℕ :=
  ∑ s : State, ∑ v : Vertex,
    lengths zipped v * δ (fun k => decide (v ∈ path s (taxon k))) i j

end DistanceSplit.Gate
