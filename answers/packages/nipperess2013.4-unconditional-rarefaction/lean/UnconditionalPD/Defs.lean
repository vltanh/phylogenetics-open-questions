import Mathlib

/-! Finite sample definitions. No assumptions encode a moment formula. -/
open scoped Classical

namespace UnconditionalPD
open Finset

-- BEGIN SHARED DEFINITIONS
/-- The actual product-law expectation over all labelled observations. -/
noncomputable def expectation {I Ω : Type*} [Fintype I] [Fintype Ω]
    (w : Ω → ℝ) (f : (I → Ω) → ℝ) : ℝ :=
  ∑ x : I → Ω, (∏ i, w (x i)) * f x

noncomputable def covariance {I Ω : Type*} [Fintype I] [Fintype Ω]
    (w : Ω → ℝ) (f g : (I → Ω) → ℝ) : ℝ :=
  expectation w (fun x => f x * g x) - expectation w f * expectation w g

/-- A selected set avoids the cut exactly when all its observations do. -/
noncomputable def avoid {I Ω : Type*} [DecidableEq Ω]
    (A : Finset Ω) (S : Finset I) (x : I → Ω) : ℝ :=
  ∏ i ∈ S, if x i ∉ A then (1 : ℝ) else 0

noncomputable def outsideMass {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (A : Finset Ω) : ℝ :=
  ∑ z, w z * if z ∉ A then (1 : ℝ) else 0

noncomputable def meanAvoid {I Ω : Type*} [DecidableEq Ω]
    (U : Finset I) (m : ℕ) (A : Finset Ω) (x : I → Ω) : ℝ :=
  (∑ S ∈ U.powersetCard m, avoid A S x) / (U.card.choose m : ℝ)

noncomputable def disjointAvoid {I Ω : Type*} [DecidableEq I] [DecidableEq Ω]
    (U : Finset I) (m k : ℕ) (A B : Finset Ω) (x : I → Ω) : ℝ :=
  (∑ S ∈ U.powersetCard m, ∑ T ∈ (U \ S).powersetCard k,
      avoid A S x * avoid B T x) /
    ((U.card.choose m : ℝ) * ((U.card-m).choose k : ℝ))

/-- Rooted PD on a chosen set of labelled observations. Cuts are descendant sets. -/
noncomputable def pd {I Ω E : Type*} [DecidableEq Ω]
    (edges : Finset E) (cuts : E → Finset Ω) (length : E → ℝ)
    (S : Finset I) (x : I → Ω) : ℝ :=
  ∑ e ∈ edges, length e * (1 - avoid (cuts e) S x)

/-- The conditional mean rarefaction curve, not one randomly rarefied PD. -/
noncomputable def rarefiedPD {I Ω E : Type*} [DecidableEq Ω]
    (U : Finset I) (m : ℕ) (edges : Finset E) (cuts : E → Finset Ω)
    (length : E → ℝ) (x : I → Ω) : ℝ :=
  (∑ S ∈ U.powersetCard m, pd edges cuts length S x) / (U.card.choose m : ℝ)

noncomputable def covarianceEstimate {I Ω E : Type*} [DecidableEq I] [DecidableEq Ω]
    (U : Finset I) (m k : ℕ) (edges : Finset E) (cuts : E → Finset Ω)
    (length : E → ℝ) (x : I → Ω) : ℝ :=
  ∑ e ∈ edges, ∑ f ∈ edges, length e * length f *
    (meanAvoid U m (cuts e) x * meanAvoid U k (cuts f) x -
      disjointAvoid U m k (cuts e) (cuts f) x)

/-- The observed labelled positions below a reference-tree edge. -/
def observedCut {I Ω : Type*} [DecidableEq Ω]
    (U : Finset I) (A : Finset Ω) (x : I → Ω) : Finset I := U.filter (fun i => x i ∈ A)

/-- Count-only formula for the disjoint avoidance probability. Natural subtractions are
truncated, and impossible terms have zero binomial factors. -/
noncomputable def pairTable (n a b c m k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (m+1),
      ((c.choose j * (n-a-c).choose (m-j) * (n-b-(m-j)).choose k : ℕ) : ℝ)) /
    ((n.choose m : ℝ) * ((n-m).choose k : ℝ))

/-- A polynomial encoding the expectation of any statistic of n Bernoulli trials;
true means outside the marked edge, with probability q. -/
noncomputable def bernsteinExpectation (n : ℕ) (f : (Fin n → Bool) → ℝ) : Polynomial ℝ :=
  ∑ x : Fin n → Bool, Polynomial.C (f x) *
    ∏ i, if x i then Polynomial.X else (1 - Polynomial.X)

noncomputable def bernoulliWeight (q : ℝ) (b : Bool) : ℝ := if b then q else 1-q

noncomputable def oneEdgeAvoid (n m : ℕ) (x : Fin n → Bool) : ℝ :=
  meanAvoid Finset.univ m {false} x

/-- The one-edge covariance polynomial. Its second term is derived from the
actual mean theorem; it is not an assumed covariance identity. -/
noncomputable def oneEdgeCovariancePolynomial (n m k : ℕ) : Polynomial ℝ :=
  bernsteinExpectation n (fun x => oneEdgeAvoid n m x * oneEdgeAvoid n k x) -
    Polynomial.X ^ (m+k)
/-- Rooted two-tip tree with strictly positive pendant lengths one and two. -/
noncomputable def twoTipCurve (n m : ℕ) (x : Fin n → Bool) : ℝ :=
  rarefiedPD Finset.univ m Finset.univ (fun b : Bool => {b})
    (fun b : Bool => if b then 2 else 1) x

noncomputable def twoTipMeanPolynomial (m : ℕ) : Polynomial ℝ :=
  Polynomial.C 3 - Polynomial.X^m - Polynomial.C 2 * (1-Polynomial.X)^m

noncomputable def twoTipCovariancePolynomial (n m k : ℕ) : Polynomial ℝ :=
  bernsteinExpectation n (fun x => twoTipCurve n m x * twoTipCurve n k x) -
    twoTipMeanPolynomial m * twoTipMeanPolynomial k
/-- Two observations at each tip in the positive-edge example. -/
def balancedFour (i : Fin 4) : Bool := decide (2 ≤ i.val)
-- END SHARED DEFINITIONS

end UnconditionalPD
