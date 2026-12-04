import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace PSASamplingChallenge

abbrev Vertex := Sum ℕ ℕ

/-- Finite graph representative. Left vertices are fixed taxon labels. -/
structure RawTree where
  vertices : Finset Vertex
  edges : Finset (Vertex × Vertex)

def joined (T : RawTree) (u v : Vertex) : Prop := (u, v) ∈ T.edges

def simplePath (T : RawTree) (u v : Vertex) (path : List Vertex) : Prop :=
  path.head? = some u ∧ path.getLast? = some v ∧ path.Nodup ∧
    List.IsChain (joined T) path

def binaryOn (T : RawTree) (L : Finset ℕ) : Prop :=
  (∀ i : ℕ, Sum.inl i ∈ T.vertices ↔ i ∈ L) ∧
  (∀ u v, joined T u v → u ∈ T.vertices ∧ v ∈ T.vertices ∧ u ≠ v ∧ joined T v u) ∧
  (∀ v ∈ T.vertices,
    (T.edges.filter fun e => e.1 = v).card =
      match v with | Sum.inl _ => 1 | Sum.inr _ => 3) ∧
  (∀ u ∈ T.vertices, ∀ v ∈ T.vertices, ∃! path, simplePath T u v path)

def fixedLabels (T U : RawTree) : Prop :=
  ∃ e : Vertex ≃ Vertex,
    (∀ i : ℕ, e (Sum.inl i) = Sum.inl i) ∧
    (∀ u, u ∈ T.vertices ↔ e u ∈ U.vertices) ∧
    (∀ u v, joined T u v ↔ joined U (e u) (e v))

/-- Attach a new leaf to an unordered edge, using a fresh internal vertex. -/
def attach (T U : RawTree) (u v : Vertex) (x : ℕ) : Prop :=
  joined T u v ∧ Sum.inl x ∉ T.vertices ∧
  ∃ i : ℕ, Sum.inr i ∉ T.vertices ∧
    U.vertices = insert (Sum.inl x) (insert (Sum.inr i) T.vertices) ∧
    U.edges = ((T.edges.erase (u, v)).erase (v, u)) ∪
      {(u, Sum.inr i), (Sum.inr i, u), (v, Sum.inr i), (Sum.inr i, v),
        (Sum.inl x, Sum.inr i), (Sum.inr i, Sum.inl x)}

noncomputable def normalizer {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) : ℝ :=
  ∑ y, w y

noncomputable def target {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (y : Ω) : ℝ :=
  w y / normalizer w

noncomputable def choiceFlow {Ω C : Type*} (a : Ω → C → ℝ)
    (q : C → Ω → Ω → ℝ) (x y : Ω) (c : C) : ℝ :=
  a x c * q c x y

noncomputable def acceptChance (wOld wNew forward reverse : ℝ) : ℝ :=
  min 1 (wNew * reverse / (wOld * forward))

noncomputable def acceptedMass {Ω C : Type*} [Fintype C] (w : Ω → ℝ)
    (a : Ω → C → ℝ) (q : C → Ω → Ω → ℝ) (x y : Ω) : ℝ :=
  ∑ c, choiceFlow a q x y c *
    acceptChance (w x) (w y) (choiceFlow a q x y c) (choiceFlow a q y x c)

noncomputable def proposalKernel {Ω C : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype C] (w : Ω → ℝ) (a : Ω → C → ℝ)
    (q : C → Ω → Ω → ℝ) (x y : Ω) : ℝ :=
  acceptedMass w a q x y +
    if x = y then 1 - (∑ z, acceptedMass w a q x z) else 0

def stochastic {Ω : Type*} [Fintype Ω] (P : Ω → Ω → ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ (∀ x, ∑ y, P x y = 1)

def stationarity {Ω : Type*} [Fintype Ω] (P : Ω → Ω → ℝ) (μ : Ω → ℝ) : Prop :=
  ∀ y, (∑ x, μ x * P x y) = μ y

noncomputable def mix {Ω : Type*} (c : ℝ) (g u : Ω → ℝ) (y : Ω) : ℝ :=
  (1-c) * g y + c * u y

noncomputable def indMetropolis {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w q : Ω → ℝ) (x y : Ω) : ℝ :=
  proposalKernel w (fun _ (_ : Unit) => 1) (fun _ _ z => q z) x y

noncomputable def iterate {Ω : Type*} [Fintype Ω] (P : Ω → Ω → ℝ)
    (μ : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => μ
  | t+1 => fun y => ∑ x, iterate P μ t x * P x y

noncomputable def totalVariation {Ω : Type*} [Fintype Ω] (μ ν : Ω → ℝ) : ℝ :=
  (∑ x, |μ x - ν x|) / 2

noncomputable def childrenMass {U : Type*} (children : U → Finset U)
    (h : U → ℝ) (parent : U) : ℝ :=
  ∑ child ∈ children parent, h child

noncomputable def residual {U : Type*} (children : U → Finset U)
    (h : U → ℝ) (parent : U) : ℝ :=
  childrenMass children h parent / h parent

noncomputable def guidedProbability {U : Type*} (children : U → Finset U)
    (h : U → ℝ) (path : ℕ → U) (d : ℕ) : ℝ :=
  ∏ k ∈ Finset.range d, h (path (k+1)) / childrenMass children h (path k)


/-- The single insertion step underlying the ordered-history bijection in Theorem 1. -/
theorem insertionInverse (L : Finset ℕ) (T U : RawTree) (x : ℕ)
    (hx : x ∉ L) (hleaves : 3 ≤ L.card)
    (hT : binaryOn T L) (hU : binaryOn U (insert x L)) :
    (T.edges.card = 2 * (2 * L.card - 3)) ∧
    (∀ u v, joined T u v → ∃ V, binaryOn V (insert x L) ∧ attach T V u v x) ∧
    ((∃ u v V, attach T V u v x ∧ fixedLabels V U) →
      ∀ a b c d V W, attach T V a b x → attach T W c d x →
        fixedLabels V U → fixedLabels W U →
        ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) ∧
    (∃ B a b, binaryOn B L ∧ attach B U a b x) := by
  sorry

/-- Theorem 1, acceptance with the same ordered pluck and insertion choice. -/
theorem localBalance {Ω C : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype C]
    (w : Ω → ℝ) (a : Ω → C → ℝ) (q : C → Ω → Ω → ℝ)
    (hw : ∀ x, 0 < w x)
    (ha : ∀ x c, 0 ≤ a x c) (hasum : ∀ x, ∑ c, a x c = 1)
    (hq : ∀ c x y, 0 ≤ q c x y) (hqsum : ∀ c x, ∑ y, q c x y = 1) :
    stochastic (proposalKernel w a q) ∧ stationarity (proposalKernel w a q) (target w) ∧
      ∀ x y, target w x * proposalKernel w a q x y =
        target w y * proposalKernel w a q y x := by
  sorry

/-- Theorem 2, global restart with uniform and guided insertion components. -/
theorem globalMixing {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (w guided ν : Ω → ℝ) (localKernel : Ω → Ω → ℝ)
    (γ δ cGuide maximum : ℝ)
    (hw : ∀ x, 0 < w x) (hmax : ∀ x, w x ≤ maximum)
    (hl : stochastic localKernel) (hstationary : stationarity localKernel (target w))
    (hguidesum : ∑ x, guided x = 1) (hcGuide : 0 ≤ cGuide)
    (hguide : ∀ x, cGuide * target w x ≤ guided x)
    (hγ : 0 < γ ∧ γ ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1)
    (hν : ∀ x, 0 ≤ ν x) (hνsum : ∑ x, ν x = 1) :
    let uniform : Ω → ℝ := fun _ => 1 / (Fintype.card Ω : ℝ)
    let q := mix δ guided uniform
    let P := fun x y => (1-γ) * localKernel x y + γ * indMetropolis w q x y
    let c := γ * ((1-δ) * cGuide +
      δ * (normalizer w / (Fintype.card Ω : ℝ)) / maximum)
    stochastic P ∧ stationarity P (target w) ∧ 0 < c ∧
      (∀ x y, c * target w y ≤ P x y ∧ 0 < P x y) ∧
      (∀ t, totalVariation (iterate P ν t) (target w) ≤ (1-c)^t) ∧
      ∀ μ : Ω → ℝ, (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
        stationarity P μ → μ = target w := by
  sorry

/-- Theorem 3, telescoping the successive guided edge probabilities. -/
theorem continuationIdentity {U : Type*}
    (children : U → Finset U) (h : U → ℝ) (path : ℕ → U)
    (d : ℕ) (wFinal : ℝ) (hh : ∀ u, 0 < h u)
    (hpath : ∀ k < d, path (k+1) ∈ children (path k)) :
    wFinal / guidedProbability children h path d =
      (wFinal / h (path d)) * h (path 0) *
        ∏ k ∈ Finset.range d, residual children h (path k) := by
  sorry

/-- Theorem 3, certified rejection envelope and proposal lower bound. -/
theorem continuationCertificate {Ω U : Type*} [Fintype Ω]
    (children : U → Finset U) (h : U → ℝ) (paths : Ω → ℕ → U)
    (base : U) (w : Ω → ℝ) (d : ℕ) (a b : ℝ) (lo hi : ℕ → ℝ)
    (hh : ∀ u, 0 < h u) (hw : ∀ x, 0 < w x)
    (hbase : ∀ x, paths x 0 = base)
    (hpath : ∀ x k, k < d → paths x (k+1) ∈ children (paths x k))
    (ha : 0 < a) (ht : ∀ x, a ≤ w x / h (paths x d) ∧ w x / h (paths x d) ≤ b)
    (hlo : ∀ k < d, 0 < lo k)
    (hr : ∀ x k, k < d →
      lo k ≤ residual children h (paths x k) ∧ residual children h (paths x k) ≤ hi k)
    (hsum : ∑ x, guidedProbability children h (paths x) d = 1) :
    let M := b * h base * ∏ k ∈ Finset.range d, hi k
    let c := (a / b) * ∏ k ∈ Finset.range d, lo k / hi k
    (∀ x, w x / guidedProbability children h (paths x) d ≤ M ∧
      c * target w x ≤ guidedProbability children h (paths x) d ∧
      guidedProbability children h (paths x) d ≤ target w x / c) ∧
      c ≤ normalizer w / M := by
  sorry

/-- Core law, expressed using the common size of every restriction fiber. -/
theorem taxonCoreLaw {Ω U : Type*} [Fintype Ω] [Fintype U]
    (core : Ω → U) (g w : Ω → ℝ) (count : ℕ) (a b : ℝ)
    (hcount : 0 < count)
    [DecidableEq U]
    (hfiber : ∀ u, (Finset.univ.filter fun x => core x = u).card = count)
    (hg : ∀ u, 0 < g u) (ha : 0 < a)
    (hweights : ∀ x, a * g (core x) ≤ w x ∧ w x ≤ b * g (core x)) :
    let q := fun x => g (core x) / ((count : ℝ) * normalizer g)
    (∀ x, (a / b) * target w x ≤ q x) ∧
      ((∀ x, w x = g (core x)) → ∀ x, q x = target w x) := by
  sorry

end PSASamplingChallenge
