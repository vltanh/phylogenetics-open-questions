module

public import Mathlib.Tactic

set_option autoImplicit false

@[expose] public section

namespace NelpRecognition.Metric

open scoped BigOperators

abbrev Vert (n : ℕ) := Fin n
abbrev Step (n : ℕ) := Vert n × (ℝ × Vert n)
abbrev WeightedPath (n : ℕ) := List (Step n)

structure Graph (n : ℕ) where
  vertices : Finset (Vert n)
  root : Vert n
  weights : Vert n → Vert n → Finset ℝ

variable {n m k : ℕ}

def arc (G : Graph n) (u v : Vert n) : Prop :=
  (G.weights u v).Nonempty

def follows (G : Graph n) : Vert n → Vert n → WeightedPath n → Prop
  | u, v, [] => u = v
  | u, v, (a, l, b) :: p => u = a ∧ l ∈ G.weights a b ∧ follows G b v p

noncomputable def pathLength (p : WeightedPath n) : ℝ :=
  (p.map (fun e => e.2.1)).sum

noncomputable def commonPrefixLength (p q : WeightedPath n) : ℝ := by
  classical
  exact pathLength ((p.zip q).takeWhile (fun a => decide (a.1 = a.2)) |>.map Prod.fst)

def Sink (G : Graph n) (v : Vert n) : Prop :=
  ∀ u, ¬ arc G v u

structure Network (n m : ℕ) where
  graph : Graph n
  labels : Fin m ↪ Vert n
  rooted : graph.root ∈ graph.vertices ∧ ∀ v ∈ graph.vertices,
    ∃ p, follows graph graph.root v p
  acyclic : ∀ u, ¬ Relation.TransGen (arc graph) u u
  noIncomingRoot : ∀ u, ¬ arc graph u graph.root
  arcEndpoints : ∀ u v, arc graph u v → u ∈ graph.vertices ∧ v ∈ graph.vertices
  positive : ∀ u v l, l ∈ graph.weights u v → 0 < l
  leaves : ∀ v, (v ∈ graph.vertices ∧ Sink graph v) ↔ ∃ x, labels x = v

def FunnelFree (N : Network n m) : Prop :=
  ∀ v ∈ N.graph.vertices, v ≠ N.graph.root →
    (∀ u, ¬ arc N.graph v u) ∨ ∃ a b, a ≠ b ∧ arc N.graph v a ∧ arc N.graph v b

def TreeTopology (N : Network n m) : Prop :=
  ∀ v ∈ N.graph.vertices, v ≠ N.graph.root → ∃! u, arc N.graph u v

def Nelp (N : Network n m) : Prop :=
  ∀ u v p q, follows N.graph u v p → follows N.graph u v q →
    pathLength p = pathLength q → p = q

def compatible (p q : WeightedPath n) : Prop :=
  ∀ e ∈ p, ∀ f ∈ q, e.2.2 = f.2.2 → e = f

def visited (u : Vert n) (p : WeightedPath n) (v : Vert n) : Prop :=
  u = v ∨ ∃ e ∈ p, e.2.2 = v

abbrev FullTreeCode (m : ℕ) := (Fin m → ℝ) × (Fin m → Fin m → ℝ)

def Displays (N : Network n m) (D : FullTreeCode m) : Prop :=
  ∃ paths : Fin m → WeightedPath n,
    (∀ x, follows N.graph N.graph.root (N.labels x) (paths x)) ∧
    (∀ x y, compatible (paths x) (paths y)) ∧
    (∀ x, D.1 x = pathLength (paths x)) ∧
    ∀ x y, D.2 x y = commonPrefixLength (paths x) (paths y)

end NelpRecognition.Metric
