import UnconditionalPD.Main

open scoped Classical

namespace UnconditionalPDChallenge
open Finset Polynomial UnconditionalPD
variable {I Ω E : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]

/- Lemma 1. Exact library statement. -/
theorem expectation_avoid (w : Ω → ℝ) (hw : ∑ z, w z = 1)
    (A : Finset Ω) (S : Finset I) :
    expectation w (avoid A S) = outsideMass w A ^ S.card := by
  exact UnconditionalPD.expectation_avoid w hw A S

/- Lemma 1. Exact library statement. -/
theorem expectation_disjoint_product (w : Ω → ℝ) (hw : ∑ z, w z = 1)
    (A B : Finset Ω) (S T : Finset I) (hST : Disjoint S T) :
    expectation w (fun x => avoid A S x * avoid B T x) =
      outsideMass w A ^ S.card * outsideMass w B ^ T.card := by
  exact UnconditionalPD.expectation_disjoint_product w hw A B S T hST

/- Proposition 2. Exact library statement. -/
theorem meanAvoid_count (U : Finset I) (m : ℕ) (A : Finset Ω) (x : I → Ω) :
    meanAvoid U m A x =
      (((U \ observedCut U A x).card.choose m : ℕ) : ℝ) / (U.card.choose m : ℝ) := by
  exact UnconditionalPD.meanAvoid_count U m A x

/- Proposition 2. Exact library statement. -/
theorem rarefiedPD_affine (U : Finset I) (m : ℕ) (hm : m ≤ U.card)
    (edges : Finset E) (cuts : E → Finset Ω) (length : E → ℝ) (x : I → Ω) :
    rarefiedPD U m edges cuts length x =
      ∑ e ∈ edges, length e * (1-meanAvoid U m (cuts e) x) := by
  exact UnconditionalPD.rarefiedPD_affine U m hm edges cuts length x

/- Proposition 2. Exact library statement. -/
theorem expected_rarefiedPD (w : Ω → ℝ) (hw : ∑ z, w z = 1)
    (U : Finset I) (m : ℕ) (hm : m ≤ U.card)
    (edges : Finset E) (cuts : E → Finset Ω) (length : E → ℝ) :
    expectation w (rarefiedPD U m edges cuts length) =
      ∑ e ∈ edges, length e * (1-outsideMass w (cuts e)^m) := by
  exact UnconditionalPD.expected_rarefiedPD w hw U m hm edges cuts length

/- Theorem 3. Exact library statement. -/
theorem covarianceEstimate_unbiased (w : Ω → ℝ) (hw : ∑ z, w z = 1)
    (U : Finset I) (m k : ℕ) (hmk : m+k ≤ U.card)
    (edges : Finset E) (cuts : E → Finset Ω) (length : E → ℝ) :
    expectation w (covarianceEstimate U m k edges cuts length) =
      covariance w (rarefiedPD U m edges cuts length) (rarefiedPD U k edges cuts length) := by
  exact UnconditionalPD.covarianceEstimate_unbiased w hw U m k hmk edges cuts length

/- Theorem 3. Exact library statement. -/
theorem varianceEstimate_unbiased (w : Ω → ℝ) (hw : ∑ z, w z = 1)
    (U : Finset I) (m : ℕ) (hm : 2*m ≤ U.card)
    (edges : Finset E) (cuts : E → Finset Ω) (length : E → ℝ) :
    expectation w (covarianceEstimate U m m edges cuts length) =
      covariance w (rarefiedPD U m edges cuts length) (rarefiedPD U m edges cuts length) := by
  exact UnconditionalPD.varianceEstimate_unbiased w hw U m hm edges cuts length

/- Theorem 4. Exact library statement. -/
theorem pair_count_table (U A B : Finset I) (hAU : A ⊆ U) (hBU : B ⊆ U)
    (m k : ℕ) :
    (∑ S ∈ (U \ A).powersetCard m, ((((U \ S) \ B).card.choose k : ℕ) : ℝ)) =
      ∑ j ∈ range (m+1),
        (((B \ A).card.choose j * (U.card-A.card-(B \ A).card).choose (m-j) *
          (U.card-B.card-(m-j)).choose k : ℕ) : ℝ) := by
  exact UnconditionalPD.pair_count_table U A B hAU hBU m k

/- Theorem 4. Exact library statement. -/
theorem disjointAvoid_table (U : Finset I) (m k : ℕ) (A B : Finset Ω) (x : I → Ω) :
    disjointAvoid U m k A B x = pairTable U.card (observedCut U A x).card
      (observedCut U B x).card ((observedCut U B x \ observedCut U A x).card) m k := by
  exact UnconditionalPD.disjointAvoid_table U m k A B x

/- Theorem 4. Exact library statement. -/
theorem pair_table_term_count (edges : Finset E) (m : ℕ) :
    (∑ _e ∈ edges, ∑ _f ∈ edges, (range (m+1)).card) = edges.card^2*(m+1) := by
  exact UnconditionalPD.pair_table_term_count edges m

/- Theorem 5. Exact library statement. -/
theorem bernstein_degree (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    (bernsteinExpectation n f).natDegree ≤ n := by
  exact UnconditionalPD.bernstein_degree n f

/- Theorem 5. Exact library statement. -/
theorem expected_twoTipCurve (n m : ℕ) (hm : m ≤ n) (q : ℝ) :
    expectation (bernoulliWeight q) (twoTipCurve n m) = (twoTipMeanPolynomial m).eval q := by
  exact UnconditionalPD.expected_twoTipCurve n m hm q

/- Theorem 5. Exact library statement. -/
theorem twoTipMean_leading (m : ℕ) (hm : 0 < m) :
    (twoTipMeanPolynomial m).coeff m = -1-2*(-1 : ℝ)^m := by
  exact UnconditionalPD.twoTipMean_leading m hm

/- Theorem 5. Exact library statement. -/
theorem twoTipCovariance_high_coefficient (n m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (hn : n < m+k) :
    (twoTipCovariancePolynomial n m k).coeff (m+k) ≠ 0 := by
  exact UnconditionalPD.twoTipCovariance_high_coefficient n m k hm hk hn

/- Theorem 5. Exact library statement. -/
theorem no_unbiased_covariance_below_threshold (n m k : ℕ) (hm0 : 0 < m) (hk0 : 0 < k)
    (hm : m ≤ n) (hk : k ≤ n) (hn : n < m+k) :
    ¬ ∃ f : (Fin n → Bool) → ℝ, ∀ q : ℝ, 0 < q → q < 1 →
      expectation (bernoulliWeight q) f =
        covariance (bernoulliWeight q) (twoTipCurve n m) (twoTipCurve n k) := by
  exact UnconditionalPD.no_unbiased_covariance_below_threshold n m k hm0 hk0 hm hk hn

/- Theorem 5. Exact library statement. -/
theorem twoTip_unbiased_covariance_iff (n m k : ℕ) (hm0 : 0 < m) (hk0 : 0 < k)
    (hm : m ≤ n) (hk : k ≤ n) :
    (∃ f : (Fin n → Bool) → ℝ, ∀ q : ℝ, 0 < q → q < 1 →
      expectation (bernoulliWeight q) f =
        covariance (bernoulliWeight q) (twoTipCurve n m) (twoTipCurve n k)) ↔ m+k ≤ n := by
  exact UnconditionalPD.twoTip_unbiased_covariance_iff n m k hm0 hk0 hm hk

/- Proposition 6. Exact library statement. -/
theorem negative_variance_example :
    covarianceEstimate (univ : Finset (Fin 4)) 2 2 univ (fun b : Bool => {b})
      (fun b : Bool => if b then 2 else 1) balancedFour = -(5/12 : ℝ) := by
  exact UnconditionalPD.negative_variance_example

end UnconditionalPDChallenge
