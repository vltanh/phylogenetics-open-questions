module

public import Mathlib

public section

open scoped Classical

namespace MuAlignmentChallenge

structure Network (n : ℕ) where
  Vertex : Type
  finite : Fintype Vertex
  root : Vertex
  arc : Vertex → Vertex → Bool
  leaf : Fin n → Vertex

def Network.IsPath {n : ℕ} (G : Network n) (u v : G.Vertex)
    (path : List G.Vertex) : Prop :=
  path.head? = some u ∧ path.getLast? = some v ∧
    ∀ e ∈ path.zip (path.drop 1), G.arc e.1 e.2 = true

def Network.inDegree {n : ℕ} (G : Network n) (v : G.Vertex) : ℕ :=
  ((@Finset.univ G.Vertex G.finite).filter (fun u => G.arc u v = true)).card

def Network.outDegree {n : ℕ} (G : Network n) (v : G.Vertex) : ℕ :=
  ((@Finset.univ G.Vertex G.finite).filter (fun u => G.arc v u = true)).card

def Network.IsSemibinaryTSTC {n : ℕ} (G : Network n) : Prop :=
  (∀ v, ∃ path, G.IsPath G.root v path) ∧
    (∀ v path, G.IsPath v v path → path.length = 1) ∧
    G.inDegree G.root = 0 ∧ Function.Injective G.leaf ∧
    (∀ v, G.outDegree v = 0 ↔ ∃ i, G.leaf i = v) ∧
    (∀ v, G.inDegree v ≤ 1 → G.outDegree v ≠ 1) ∧
    (∀ v, 2 ≤ G.inDegree v → G.inDegree v = 2 ∧ G.outDegree v = 1 ∧
      (∀ w, G.arc v w = true → G.inDegree w = 1) ∧
      ∃ p w, G.arc p v = true ∧ G.arc p w = true ∧ G.inDegree w = 1) ∧
    ∃ time : G.Vertex → ℕ, time G.root = 0 ∧
      ∀ u v, G.arc u v = true →
        (G.inDegree v ≤ 1 → time u < time v) ∧
        (2 ≤ G.inDegree v → time u = time v)

def ArcIso {n : ℕ} (G H : Network n) (f : G.Vertex ≃ H.Vertex) : Prop :=
  f G.root = H.root ∧ (∀ i, f (G.leaf i) = H.leaf i) ∧
    ∀ u v, G.arc u v = H.arc (f u) (f v)

def Isomorphic {n : ℕ} (G H : Network n) : Prop :=
  ∃ f : G.Vertex ≃ H.Vertex, ArcIso G H f

noncomputable def Network.mu {n : ℕ} (G : Network n) (v : G.Vertex) (i : Fin n) : ℕ :=
  Nat.card {path : List G.Vertex // G.IsPath v (G.leaf i) path}

noncomputable def Network.muMultiplicity {n : ℕ} (G : Network n)
    (vector : Fin n → ℕ) : ℕ :=
  ((@Finset.univ G.Vertex G.finite).filter (fun v => G.mu v = vector)).card

def rawCost {n : ℕ} (a b : Fin n → ℕ) : ℕ :=
  (Finset.univ : Finset (Fin n)).sum fun i => (a i - b i) + (b i - a i)

def cappedCost {n : ℕ} (gap : ℕ) (a b : Fin n → ℕ) : ℕ :=
  min (2 * gap) (rawCost a b)

def ValidMatching {n : ℕ} (G H : Network n) (pairs : Finset (G.Vertex × H.Vertex)) : Prop :=
  (G.root, H.root) ∈ pairs ∧
    (∀ i, (G.leaf i, H.leaf i) ∈ pairs) ∧
    (∀ u v w, (u, v) ∈ pairs → (u, w) ∈ pairs → v = w) ∧
    (∀ u v w, (u, w) ∈ pairs → (v, w) ∈ pairs → u = v)

abbrev Matching {n : ℕ} (G H : Network n) :=
  {pairs : Finset (G.Vertex × H.Vertex) // ValidMatching G H pairs}

noncomputable def weight {n : ℕ} (gap : ℕ) (G H : Network n)
    (matching : Matching G H) : ℕ :=
  matching.val.sum (fun uv => cappedCost gap (G.mu uv.1) (H.mu uv.2)) +
    gap * ((@Fintype.card G.Vertex G.finite - matching.val.card) +
      (@Fintype.card H.Vertex H.finite - matching.val.card))

noncomputable def distance {n : ℕ} (gap : ℕ) (G H : Network n) : ℕ :=
  sInf {d : ℕ | ∃ matching : Matching G H, weight gap G H matching = d}

/-- Published separation lemma, Cardona et al. (2008), Theorem 6. -/
theorem source_mu_separation {n : ℕ} (G H : Network n)
    (hG : G.IsSemibinaryTSTC) (hH : H.IsSemibinaryTSTC)
    (same : G.muMultiplicity = H.muMultiplicity) : Isomorphic G H := by
  -- Formalize the reversible T/TR/H/HR reductions and their action
  -- on the vector multiset, as in the cited proof.
  sorry

/-- Theorem 1, the optimal value is a metric up to labelled isomorphism. -/
theorem alignment_metric (n gap : ℕ) (hn : 0 < n) (hg : 0 < gap) :
    (∀ G H : Network n, G.IsSemibinaryTSTC → H.IsSemibinaryTSTC →
      (distance gap G H = 0 ↔ Isomorphic G H)) ∧
    (∀ G H : Network n, G.IsSemibinaryTSTC → H.IsSemibinaryTSTC →
      distance gap G H = distance gap H G) ∧
    ∀ G H K : Network n, G.IsSemibinaryTSTC → H.IsSemibinaryTSTC → K.IsSemibinaryTSTC →
      distance gap G K ≤ distance gap G H + distance gap H K := by
  -- The three padded lists have a common size. Compose their
  -- matchings and use the capped vector metric with dummy points.
  -- Use source_mu_separation for distance zero.
  sorry

/-- Theorem 1, an optimal matching can omit all capped unanchored pairs. -/
theorem optimal_without_saturated_pairs {n gap : ℕ} (hn : 0 < n) (hg : 0 < gap)
    (G H : Network n) (hG : G.IsSemibinaryTSTC) (hH : H.IsSemibinaryTSTC) :
    ∃ matching : Matching G H, weight gap G H matching = distance gap G H ∧
      ∀ u v, (u, v) ∈ matching.val → u ≠ G.root → (∀ i, u ≠ G.leaf i) →
        cappedCost gap (G.mu u) (H.mu v) < 2 * gap := by
  -- Attain the finite minimum, then replace capped unanchored
  -- edges by their two gaps without changing the cost.
  sorry

/-- Theorem 1, a zero optimum has an arc-preserving matching. -/
theorem zero_optimum_has_iso {n gap : ℕ} (hn : 0 < n) (hg : 0 < gap)
    (G H : Network n) (hG : G.IsSemibinaryTSTC) (hH : H.IsSemibinaryTSTC)
    (zero : distance gap G H = 0) :
    ∃ matching : Matching G H, weight gap G H matching = 0 ∧
      ∃ f : G.Vertex ≃ H.Vertex, ArcIso G H f ∧
        ∀ u v, (u, v) ∈ matching.val ↔ f u = v := by
  -- Choose the isomorphism extracted by reversing the labelled
  -- reductions. Every vector is preserved by this isomorphism.
  sorry

/-- The two occurrence bits on each overlay edge recover both input graphs. -/
theorem matching_has_lossless_overlay {n : ℕ} (G H : Network n)
    (matching : Matching G H) :
    ∃ (Position : Type) (left : G.Vertex ↪ Position) (right : H.Vertex ↪ Position)
      (flags : Position → Position → Bool × Bool),
      (∀ u v, left u = right v ↔ (u, v) ∈ matching.val) ∧
      (∀ u v, (flags (left u) (left v)).1 = G.arc u v) ∧
      (∀ u v, (flags (right u) (right v)).2 = H.arc u v) := by
  -- Identify matched pairs in the disjoint union. Each input
  -- injects into the resulting positions, so the two marks recover its arcs.
  sorry

end MuAlignmentChallenge
