import Mathlib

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

namespace NelpPairsChallenge
open NelpPairs

variable {n m k : ℕ}

theorem branch_retained (N : Network n m) (hFree : FunnelFree N)
    (v : Vert n) (x : Fin m)
    (branch : ∃ a b, a ≠ b ∧ arc N.graph v a ∧ arc N.graph v b)
    (descendant : ∃ p, follows N.graph v (N.labels x) p) :
    ∃ y, y ≠ x ∧
      (∃ a b, ∃ P Q : WeightedPath n,
        a ≠ b ∧ arc N.graph v a ∧ arc N.graph v b ∧
        follows N.graph a (N.labels x) P ∧ follows N.graph b (N.labels y) Q ∧
        ∀ w, visited a P w → ¬ visited b Q w) ∧
      ∀ R, PairReduction N x y R → v ∈ R.graph.vertices := by
  sorry

theorem restriction_observation (N : Network n m) (x y : Fin m) (hxy : x ≠ y) :
    (∃ R, PairReduction N x y R) ∧
    (∀ R, PairReduction N x y R →
      ∀ h p q, PairDisplay R 0 1 h p q ↔ PairDisplay N x y h p q) ∧
    ∀ h p q, PairDisplay N x y h p q ↔ ∃ D, Displays N D ∧
      h = D.2 x y ∧ p = D.1 x - h ∧ q = D.1 y - h := by
  sorry

theorem nelp_detected_by_pairs (N : Network n m) (hFree : FunnelFree N) :
    (Nelp N ↔ ∀ x y R, PairReduction N x y R → Nelp R) ∧
    (¬ Nelp N → ∃ x y, x ≠ y ∧
      ∀ R, PairReduction N x y R → ¬ Nelp R) := by
  sorry

theorem mixed_reduces_to_two (N : Network n m) (M : Network k m)
    (hN : FunnelFree N) (hM : FunnelFree M)
    (hMix : ¬ Nelp N ∧ Nelp M) (hObs : Indistinguishable N M) :
    ∃ x y, ∃ (P : Network n 2) (Q : Network k 2),
      PairReduction N x y P ∧ PairReduction M x y Q ∧
      ¬ Nelp P ∧ Nelp Q ∧ Indistinguishable P Q := by
  sorry

theorem rectangular_rigidity (N : Network n 2) (hFree : FunnelFree N)
    (hRect : Rectangular N) :
    TreeTopology N ∧
    ∀ (M : Network k 2), FunnelFree M → Indistinguishable N M → Isomorphic N M := by
  sorry

theorem tree_side_distinguishes (N : Network n m) (M : Network k m)
    (hN : FunnelFree N) (hM : FunnelFree M) (hObs : Indistinguishable N M)
    (hTree : TreeTopology N ∨ TreeTopology M ∨
      ∀ x y R, PairReduction N x y R → Rectangular R) :
    Nelp N ↔ Nelp M := by
  sorry

theorem integer_witness (N : Network n m) (M : Network k m)
    (hN : FunnelFree N) (hM : FunnelFree M)
    (hMix : ¬ Nelp N ∧ Nelp M) (hObs : Indistinguishable N M) :
    let d := sizeLengths N + sizeLengths M
    ∃ (N' : Network n m) (M' : Network k m),
      sameShape N N' ∧ sameShape M M' ∧ FunnelFree N' ∧ FunnelFree M' ∧
      ¬ Nelp N' ∧ Nelp M' ∧ Indistinguishable N' M' ∧
      integerLengths N' d ∧ integerLengths M' d := by
  sorry

theorem simultaneous_maxima {n : ℕ} (N : Network n 2) (hf : FunnelFree N) :
    (TreeTopology N ↔ Rectangular N) ∧
    (Rectangular N ↔ ∃ h p q, PairDisplay N 0 1 h p q ∧
      ∀ d a b, PairDisplay N 0 1 d a b → d ≤ h ∧ a ≤ p ∧ b ≤ q) := by
  sorry

theorem integer_reweight (N : Network n m) (M : Network k m) (hObs : Indistinguishable N M) :
    let d := sizeLengths N + sizeLengths M
    ∃ (N' : Network n m) (M' : Network k m),
      sameShape N N' ∧ sameShape M M' ∧
      (FunnelFree N' ↔ FunnelFree N) ∧ (FunnelFree M' ↔ FunnelFree M) ∧
      (Nelp N' ↔ Nelp N) ∧ (Nelp M' ↔ Nelp M) ∧ Indistinguishable N' M' ∧
      integerLengths N' d ∧ integerLengths M' d := by
  sorry

theorem survives {N : Network n m} {p q : WeightedPath n} (hFree : FunnelFree N) (x : Fin m)
    (hp : follows N.graph N.graph.root (N.labels x) p)
    (hq : follows N.graph N.graph.root (N.labels x) q)
    (e : pathLength p = pathLength q) (ne : p ≠ q) :
    ∃ y, x ≠ y ∧ ∀ R, PairReduction N x y R →
      ∃ a b, follows R.graph R.graph.root (R.labels 0) a ∧
        follows R.graph R.graph.root (R.labels 0) b ∧ pathLength a = pathLength p ∧
        pathLength b = pathLength q ∧ a ≠ b := by
  sorry

end NelpPairsChallenge
