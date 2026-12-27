module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace NelpPairs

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

def Indistinguishable (N : Network n m) (M : Network k m) : Prop :=
  ∀ D, Displays N D ↔ Displays M D

def PairDisplay (N : Network n m) (x y : Fin m) (h p q : ℝ) : Prop :=
  ∃ P Q : WeightedPath n,
    follows N.graph N.graph.root (N.labels x) P ∧
    follows N.graph N.graph.root (N.labels y) Q ∧ compatible P Q ∧
    h = commonPrefixLength P Q ∧ p = pathLength P - h ∧ q = pathLength Q - h

noncomputable def prune (N : Network n m) (x y : Fin m) : Graph n := by
  classical
  let kept := N.graph.vertices.filter fun v =>
    ∃ p, follows N.graph v (N.labels x) p ∨ follows N.graph v (N.labels y) p
  exact ⟨kept, N.graph.root, fun u v =>
    if u ∈ kept ∧ v ∈ kept then N.graph.weights u v else ∅⟩

noncomputable def collapse (G : Graph n) (v w : Vert n) : Graph n := by
  classical
  exact ⟨G.vertices.erase v, G.root, fun a b =>
    if a = v ∨ b = v then ∅
    else if b = w then G.weights a b ∪
      ((G.weights a v).product (G.weights v w)).image (fun p => p.1 + p.2)
    else G.weights a b⟩

def Suppress (G H : Graph n) : Prop :=
  ∃ v w, v ∈ G.vertices ∧ v ≠ G.root ∧ arc G v w ∧
    (∀ a, arc G v a → a = w) ∧ H = collapse G v w

def PairReduction (N : Network n m) (x y : Fin m) (P : Network n 2) : Prop :=
  x ≠ y ∧ P.labels 0 = N.labels x ∧ P.labels 1 = N.labels y ∧ FunnelFree P ∧
    Relation.ReflTransGen Suppress (prune N x y) P.graph

def Rectangular (N : Network n 2) : Prop :=
  ∃ (H P Q : Finset ℝ), H.Nonempty ∧ P.Nonempty ∧ Q.Nonempty ∧
    ∀ h p q, PairDisplay N 0 1 h p q ↔ h ∈ H ∧ p ∈ P ∧ q ∈ Q

def Isomorphic (N : Network n m) (M : Network k m) : Prop :=
  ∃ f : ↥N.graph.vertices ≃ ↥M.graph.vertices,
    (∀ a, a.val = N.graph.root ↔ (f a).val = M.graph.root) ∧
    (∀ i a, a.val = N.labels i ↔ (f a).val = M.labels i) ∧
    ∀ a b, N.graph.weights a.val b.val = M.graph.weights (f a).val (f b).val

def sameShape (N M : Network n m) : Prop :=
  N.graph.root = M.graph.root ∧ N.graph.vertices = M.graph.vertices ∧
    N.labels = M.labels ∧
    ∀ u v, (N.graph.weights u v).card = (M.graph.weights u v).card

def sizeLengths (N : Network n m) : ℕ :=
  ∑ u : Vert n, ∑ v : Vert n, (N.graph.weights u v).card

def integerLengths (N : Network n m) (d : ℕ) : Prop :=
  ∀ u v l, l ∈ N.graph.weights u v → ∃ a : ℕ, 0 < a ∧ l = (a : ℝ) ∧ a^2 ≤ d^d

end NelpPairs
-- END SHARED DEFINITIONS
