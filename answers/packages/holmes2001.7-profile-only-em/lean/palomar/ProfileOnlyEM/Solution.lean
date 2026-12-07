module

public import ProfileOnlyEM.Main

/-! Proofs for finite equilibrium-profile pruning and fitting. -/

@[expose] public section

namespace ProfileOnlyEMChallenge

open ProfileOnlyEM
open scoped BigOperators

/-- Equation (4), reduced pruning value, nonnegativity and degree bound. -/
theorem sitePruning
    {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (c : Fin r) (t : ResidueTree A) (p : Profile A r)
    (ht : t.valid) (hp : PositiveProfiles p) :
    polynomialValue (residuePolynomial c t) p = finiteTreeMass (fun a => p (c,a)) t ∧
    ∀ mon ∈ residuePolynomial c t, 0 ≤ mon.2 ∧
      (∑ i, mon.1 i) ≤ t.labels.length := by
  exact ProfileOnlyEM.sitePruning c t p ht hp

/-- Theorem 1, visible draw count from the derivative of the finite polynomial. -/
theorem visibleCountDerivative
    {A : Type} [Fintype A] [DecidableEq A] {r m : ℕ}
    (a : Exponents A r m → ℝ) (p : Profile A r) (i : Fin r × A)
    (hp : PositiveProfiles p) (hL : 0 < aggregateValue a p) :
    HasDerivAt (fun x : ℝ => aggregateValue a (Function.update p i x))
      (posteriorCount a p i * aggregateValue a p / p i) (p i) := by
  exact ProfileOnlyEM.visibleCountDerivative a p i hp hL

/-- Theorem 2, positive pseudocount update, unique surrogate optimum and strict penalized improvement. -/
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

/-- Theorem 3, invertibility of the one-site geometric design. -/
theorem oneSiteDesignInvertible
    {A : Type} [Fintype A] {r : ℕ} (m : OneSite A r) (hm : m.Valid) :
    Matrix.det (design m) ≠ 0 := by
  exact ProfileOnlyEM.oneSiteDesignInvertible m hm

/-- Theorem 3, injective recovery from the one-site linear summaries. -/
theorem oneSiteFromSummaries
    {A : Type} [Fintype A] {r : ℕ} (m : OneSite A r) (hm : m.Valid)
    (p q : Profile A r)
    (h : ∀ s a, (∑ c, design m s c * p (c,a)) = ∑ c, design m s c * q (c,a)) :
    p = q := by
  exact ProfileOnlyEM.oneSiteFromSummaries m hm p q h

end ProfileOnlyEMChallenge
