import UnconditionalPD.Estimator

open scoped Classical

namespace UnconditionalPD
open Finset Polynomial

/-- Every statistic of n Bernoulli observations has an expectation polynomial of degree at most n. -/
theorem bernstein_degree (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    (bernsteinExpectation n f).natDegree ≤ n := by
  unfold bernsteinExpectation
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x hx
  have hfactor : ∀ i : Fin n,
      (if x i then (X : Polynomial ℝ) else 1-X).natDegree ≤ 1 := by
    intro i
    cases h : x i
    · simpa using Polynomial.natDegree_sub_le (1 : Polynomial ℝ) X
    · simp
  have hp : (∏ i : Fin n, if x i then (X : Polynomial ℝ) else 1-X).natDegree ≤ n := by
    apply (Polynomial.natDegree_prod_le _ _).trans
    calc
      (∑ i : Fin n, (if x i then (X : Polynomial ℝ) else 1-X).natDegree) ≤
          ∑ _i : Fin n, 1 := sum_le_sum (fun i _ => hfactor i)
      _ = n := by simp
  exact (Polynomial.natDegree_mul_le).trans (by simpa using hp)

theorem bernstein_eval (n : ℕ) (f : (Fin n → Bool) → ℝ) (q : ℝ) :
    (bernsteinExpectation n f).eval q = expectation (bernoulliWeight q) f := by
  simp [bernsteinExpectation, expectation, bernoulliWeight, mul_comm,
    Polynomial.eval_finsetSum, Polynomial.eval_prod, apply_ite (Polynomial.eval q)]
  apply Finset.sum_congr
  · ext x; simp
  · intros; rfl

theorem bernoulli_normalized (q : ℝ) : ∑ b : Bool, bernoulliWeight q b = 1 := by
  simp [Fintype.sum_bool, bernoulliWeight]

/-- The strictly positive two-tip witness has the stated nonconstant mean polynomial. -/
theorem expected_twoTipCurve (n m : ℕ) (hm : m ≤ n) (q : ℝ) :
    expectation (bernoulliWeight q) (twoTipCurve n m) = (twoTipMeanPolynomial m).eval q := by
  unfold twoTipCurve
  rw [expected_rarefiedPD (bernoulliWeight q) (bernoulli_normalized q)
    univ m (by simpa using hm)]
  simp [outsideMass, Fintype.sum_bool, bernoulliWeight, twoTipMeanPolynomial]
  ring

theorem twoTipMean_degree (m : ℕ) : (twoTipMeanPolynomial m).natDegree ≤ m := by
  have hbase : (1-(X : Polynomial ℝ)).natDegree ≤ 1 := by
    simpa using Polynomial.natDegree_sub_le (1 : Polynomial ℝ) X
  have hp : ((1-(X : Polynomial ℝ))^m).natDegree ≤ m := by
    simpa using Polynomial.natDegree_pow_le_of_le m hbase
  have hlast : (C (2 : ℝ) * (1-X)^m).natDegree ≤ m := by
    exact Polynomial.natDegree_mul_le.trans (by simpa using hp)
  unfold twoTipMeanPolynomial
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · apply (Polynomial.natDegree_sub_le _ _).trans
    exact max_le (by simp) (Polynomial.natDegree_X_pow_le m)
  · exact hlast

theorem twoTipMean_leading (m : ℕ) (hm : 0 < m) :
    (twoTipMeanPolynomial m).coeff m = -1-2*(-1 : ℝ)^m := by
  have hbase : (1-(X : Polynomial ℝ)).natDegree ≤ 1 := by
    simpa using Polynomial.natDegree_sub_le (1 : Polynomial ℝ) X
  have hp : ((1-(X : Polynomial ℝ))^m).coeff m = (-1 : ℝ)^m := by
    simpa [Polynomial.coeff_one] using (Polynomial.coeff_pow_of_natDegree_le (m := m) hbase)
  simp [twoTipMeanPolynomial, hp, hm.ne', Polynomial.coeff_C_mul, Polynomial.coeff_C]

theorem twoTipMean_leading_ne_zero (m : ℕ) (hm : 0 < m) :
    (twoTipMeanPolynomial m).coeff m ≠ 0 := by
  rw [twoTipMean_leading m hm]
  rcases neg_one_pow_eq_or ℝ m with h | h <;> norm_num [h]

/-- The covariance polynomial is the covariance of actual labelled observations. -/
theorem twoTipCovariance_eval (n m k : ℕ) (hm : m ≤ n) (hk : k ≤ n) (q : ℝ) :
    (twoTipCovariancePolynomial n m k).eval q =
      covariance (bernoulliWeight q) (twoTipCurve n m) (twoTipCurve n k) := by
  simp only [twoTipCovariancePolynomial, Polynomial.eval_sub, Polynomial.eval_mul,
    bernstein_eval, covariance, expected_twoTipCurve n m hm q, expected_twoTipCurve n k hk q]

/-- Above the observed sample degree, the product of means has a nonzero top coefficient. -/
theorem twoTipCovariance_high_coefficient (n m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (hn : n < m+k) :
    (twoTipCovariancePolynomial n m k).coeff (m+k) ≠ 0 := by
  have hlow : (bernsteinExpectation n (fun x => twoTipCurve n m x * twoTipCurve n k x)).coeff (m+k) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt ((bernstein_degree n _).trans_lt hn)
  simp only [twoTipCovariancePolynomial, Polynomial.coeff_sub, hlow, zero_sub]
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (twoTipMean_degree m) (twoTipMean_degree k)]
  exact neg_ne_zero.mpr (mul_ne_zero (twoTipMean_leading_ne_zero m hm)
    (twoTipMean_leading_ne_zero k hk))

/-- No statistic, even one depending on the order of all observations, can be unbiased
for this positive-edge tree's covariance at depths whose sum exceeds n. -/
theorem no_unbiased_covariance_below_threshold (n m k : ℕ) (hm0 : 0 < m) (hk0 : 0 < k)
    (hm : m ≤ n) (hk : k ≤ n) (hn : n < m+k) :
    ¬ ∃ f : (Fin n → Bool) → ℝ, ∀ q : ℝ, 0 < q → q < 1 →
      expectation (bernoulliWeight q) f =
        covariance (bernoulliWeight q) (twoTipCurve n m) (twoTipCurve n k) := by
  rintro ⟨f, hf⟩
  have heq : bernsteinExpectation n f = twoTipCovariancePolynomial n m k := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).mono
    intro q hq
    change (bernsteinExpectation n f).eval q = (twoTipCovariancePolynomial n m k).eval q
    rw [bernstein_eval, twoTipCovariance_eval n m k hm hk]
    exact hf q hq.1 hq.2
  have hz : (bernsteinExpectation n f).coeff (m+k) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt ((bernstein_degree n f).trans_lt hn)
  rw [heq] at hz
  exact twoTipCovariance_high_coefficient n m k hm0 hk0 hn hz

/-- The sample-size requirement is sharp already on one fixed two-tip positive-length tree. -/
theorem twoTip_unbiased_covariance_iff (n m k : ℕ) (hm0 : 0 < m) (hk0 : 0 < k)
    (hm : m ≤ n) (hk : k ≤ n) :
    (∃ f : (Fin n → Bool) → ℝ, ∀ q : ℝ, 0 < q → q < 1 →
      expectation (bernoulliWeight q) f =
        covariance (bernoulliWeight q) (twoTipCurve n m) (twoTipCurve n k)) ↔ m+k ≤ n := by
  constructor
  · intro h
    by_contra hn
    exact no_unbiased_covariance_below_threshold n m k hm0 hk0 hm hk (by omega) h
  · intro hn
    refine ⟨covarianceEstimate univ m k univ (fun b : Bool => {b})
      (fun b : Bool => if b then 2 else 1), ?_⟩
    intro q _ _
    exact covarianceEstimate_unbiased (bernoulliWeight q) (bernoulli_normalized q)
      univ m k (by simpa using hn) univ (fun b : Bool => {b})
      (fun b : Bool => if b then 2 else 1)

/-- Exact unbiased variance estimates need not be nonnegative on an individual sample. -/
theorem negative_variance_example :
    covarianceEstimate (univ : Finset (Fin 4)) 2 2 univ (fun b : Bool => {b})
      (fun b : Bool => if b then 2 else 1) balancedFour = -(5/12 : ℝ) := by
  have ha : (observedCut (univ : Finset (Fin 4)) {false} balancedFour).card = 2 := by decide
  have hb : (observedCut (univ : Finset (Fin 4)) {true} balancedFour).card = 2 := by decide
  have hoa : ((univ : Finset (Fin 4)) \ observedCut univ {false} balancedFour).card = 2 := by decide
  have hob : ((univ : Finset (Fin 4)) \ observedCut univ {true} balancedFour).card = 2 := by decide
  have hab : (observedCut (univ : Finset (Fin 4)) {false} balancedFour \
      observedCut univ {true} balancedFour).card = 2 := by decide
  have hba : (observedCut (univ : Finset (Fin 4)) {true} balancedFour \
      observedCut univ {false} balancedFour).card = 2 := by decide
  norm_num [covarianceEstimate, Fintype.sum_bool, meanAvoid_count, disjointAvoid_table,
    ha, hb, hoa, hob, hab, hba, pairTable, sum_range_succ, show Nat.choose 4 2 = 6 by decide]

end UnconditionalPD
