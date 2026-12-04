import PSASampling.Defs

set_option autoImplicit false

open scoped BigOperators

namespace PSASamplingChallenge

open PSASampling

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
