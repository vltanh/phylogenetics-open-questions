module

public import Mathlib

@[expose] public section

open scoped Classical

namespace MuAlignment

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

def paddedCost {n : ℕ} (gap : ℕ) : Option (Fin n → ℕ) → Option (Fin n → ℕ) → ℕ
  | none, none => 0
  | some a, some b => cappedCost gap a b
  | none, some _ | some _, none => gap

def paddedWeight {n k : ℕ} (gap : ℕ) (a b : Fin k → Option (Fin n → ℕ)) (σ : Equiv.Perm (Fin k)) : ℕ :=
  ∑ i, paddedCost gap (a i) (b (σ i))

noncomputable def paddedDistance {n k : ℕ} (gap : ℕ) (a b : Fin k → Option (Fin n → ℕ)) : ℕ :=
  sInf {w : ℕ | ∃ σ : Equiv.Perm (Fin k), paddedWeight gap a b σ = w}

end MuAlignment
