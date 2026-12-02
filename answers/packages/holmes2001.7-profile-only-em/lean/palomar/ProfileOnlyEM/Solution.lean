module

public import ProfileOnlyEM.Main

/-! These wrappers refer to the unfinished library proofs. -/

@[expose] public section

namespace ProfileOnlyEMChallenge

open ProfileOnlyEM
open scoped BigOperators

/-- Equation (4), reduced U/V polynomial pruning. -/
theorem sitePruning
    {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (c : Fin r) (t : ResidueTree A) (p : Profile A r)
    (ht : t.valid) (hp : PositiveProfiles p) :
    polynomialValue (residuePolynomial c t) p = finiteTreeMass (fun a => p (c,a)) t ∧
    ∀ mon ∈ residuePolynomial c t, 0 ≤ mon.2 ∧
      (∑ i, mon.1 i) ≤ t.labels.length := by
  exact ProfileOnlyEM.sitePruning c t p ht hp

/-- Theorem 1, positive finite polynomial for the raw words. -/
theorem visiblePolynomial
    {A H : Type} [Fintype A] [DecidableEq A] [Countable H] {r k : ℕ}
    (model : HistoryModel H r k) (w : LeafWords A k) (hm : model.Valid)
    (p : Profile A r) (hp : PositiveProfiles p) :
    let m : ℕ := ∑ i, (w i).length
    let a : Exponents A r m → ℝ := fun n => rawCoefficient model w (fun i => (n i).val)
    rawLikelihood model w p = aggregateValue a p ∧
      (∀ n, 0 ≤ a n) ∧ ∀ n, m < (∑ i, (n i).val) → a n = 0 := by
  exact ProfileOnlyEM.visiblePolynomial model w hm p hp

/-- Theorem 1, derivative of the extension gives posterior counts. -/
theorem visibleCountDerivative
    {A : Type} [Fintype A] [DecidableEq A] {r m : ℕ}
    (a : Exponents A r m → ℝ) (p : Profile A r) (i : Fin r × A)
    (hp : PositiveProfiles p) (hL : 0 < aggregateValue a p) :
    HasDerivAt (fun x : ℝ => aggregateValue a (Function.update p i x))
      (posteriorCount a p i * aggregateValue a p / p i) (p i) := by
  exact ProfileOnlyEM.visibleCountDerivative a p i hp hL

/-- Theorem 2, positive unique surrogate maximizer and strict monotonicity. -/
theorem penalizedUpdate
    {A : Type} [Fintype A] {r m F : ℕ}
    (a : Fin F → Exponents A r m → ℝ) (beta p : Profile A r)
    (hn : ∀ f n, 0 ≤ a f n) (hb : ∀ i, 0 < beta i) (hp : PositiveProfiles p)
    (hl : ∀ f, 0 < aggregateValue (a f) p) :
    let counts : Profile A r := fun i => ∑ f, posteriorCount (a f) p i
    let q := emProfiles counts beta
    let surrogate : Profile A r → ℝ :=
      fun z => ∑ i, (counts i + beta i) * Real.log (z i)
    PositiveProfiles q ∧ (∀ f, 0 < aggregateValue (a f) q) ∧
    (∀ z, PositiveProfiles z →
      surrogate z ≤ surrogate q ∧ (surrogate z = surrogate q → z = q)) ∧
    penalized a beta p ≤ penalized a beta q ∧
      (p ≠ q → penalized a beta p < penalized a beta q) := by
  exact ProfileOnlyEM.penalizedUpdate a beta p hn hb hp hl

/-- Theorem 3, exact joint summary and identification from raw words. -/
theorem oneSiteIdentification
    {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (m : OneSite A r) (p : Profile A r) (hm : m.Valid) (hp : PositiveProfiles p) :
    Matrix.det (design m) ≠ 0 ∧
    (∀ s a, summaryMass m p s a = ∑ c, design m s c * p (c,a)) ∧
    ∀ q, PositiveProfiles q → observeWord m p = observeWord m q → p = q := by
  exact ProfileOnlyEM.oneSiteIdentification m p hm hp

/-- Theorem 3, unbiased linear estimate and simultaneous finite-sample bound. -/
theorem finiteSampleProfiles
    {A : Type} [Fintype A] [DecidableEq A] {r F : ℕ}
    (m : OneSite A r) (p : Profile A r)
    (project : (Fin F → Word A) → Profile A r) (delta : ℝ)
    (hm : m.Valid) (hp : PositiveProfiles p)
    (hF : 0 < F) (hd₀ : 0 < delta) (hd₁ : delta < 1)
    (hproj : ∀ x, closest (linearEstimate m x) (project x)) :
    let joint : (Fin F → Word A) → ℝ := fun x => ∏ f, observeWord m p (x f)
    let bound := 2 * matrixNorm ((design m)⁻¹) *
      Real.sqrt (Real.log (2*(r : ℝ)*(Fintype.card A : ℝ)/delta)/(2*(F : ℝ)))
    (∀ i, (∑' x : Fin F → Word A, joint x * linearEstimate m x i) = p i) ∧
    1-delta ≤ (∑' x : Fin F → Word A,
      if ∀ i, |project x i-p i| ≤ bound then joint x else 0) := by
  exact ProfileOnlyEM.finiteSampleProfiles m p project delta hm hp hF hd₀ hd₁ hproj

end ProfileOnlyEMChallenge
