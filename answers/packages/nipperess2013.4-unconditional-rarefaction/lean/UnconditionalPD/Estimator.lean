import UnconditionalPD.Probability
import UnconditionalPD.Counting

open scoped Classical

namespace UnconditionalPD
open Finset
variable {I Ω E : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]

/-- The subset-average definition is the usual edge-count rarefaction curve. -/
theorem rarefiedPD_affine (U : Finset I) (m : ℕ) (hm : m ≤ U.card)
    (edges : Finset E) (cuts : E → Finset Ω) (length : E → ℝ) (x : I → Ω) :
    rarefiedPD U m edges cuts length x =
      ∑ e ∈ edges, length e * (1-meanAvoid U m (cuts e) x) := by
  have hc : (U.card.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hm))
  unfold rarefiedPD pd
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro e he
  rw [← mul_sum, mul_div_assoc]
  congr 1
  simp only [meanAvoid, sum_sub_distrib, sum_const, card_powersetCard, nsmul_eq_mul, mul_one]
  field_simp <;> ring

/-- The population expectation is the known rooted PD accumulation curve. -/
theorem expected_rarefiedPD (w : Ω → ℝ) (hw : ∑ z, w z = 1)
    (U : Finset I) (m : ℕ) (hm : m ≤ U.card)
    (edges : Finset E) (cuts : E → Finset Ω) (length : E → ℝ) :
    expectation w (rarefiedPD U m edges cuts length) =
      ∑ e ∈ edges, length e * (1-outsideMass w (cuts e)^m) := by
  have hfun : rarefiedPD U m edges cuts length =
      (fun x => ∑ e ∈ edges, length e * (1-meanAvoid U m (cuts e) x)) := by
    funext x
    exact rarefiedPD_affine U m hm edges cuts length x
  rw [hfun, expectation_sum]
  apply sum_congr rfl
  intro e he
  rw [expectation_smul, expectation_sub, expectation_const w hw,
    expected_meanAvoid w hw U m hm]

theorem covariance_sum_left {J : Type*} (w : Ω → ℝ) (s : Finset J)
    (f : J → (I → Ω) → ℝ) (g : (I → Ω) → ℝ) :
    covariance w (fun x => ∑ j ∈ s, f j x) g = ∑ j ∈ s, covariance w (f j) g := by
  unfold covariance
  simp_rw [sum_mul]
  rw [expectation_sum, expectation_sum]
  simp [sum_mul, sum_sub_distrib]

theorem covariance_sum_right {J : Type*} (w : Ω → ℝ) (s : Finset J)
    (f : (I → Ω) → ℝ) (g : J → (I → Ω) → ℝ) :
    covariance w f (fun x => ∑ j ∈ s, g j x) = ∑ j ∈ s, covariance w f (g j) := by
  unfold covariance
  simp_rw [mul_sum]
  rw [expectation_sum, expectation_sum]
  simp [mul_sum, sum_sub_distrib]

theorem covariance_smul (w : Ω → ℝ) (a b : ℝ) (f g : (I → Ω) → ℝ) :
    covariance w (fun x => a*f x) (fun x => b*g x) = a*b*covariance w f g := by
  have hf : (fun x => (a*f x)*(b*g x)) = (fun x => (a*b)*(f x*g x)) := by
    funext x
    ring
  unfold covariance
  rw [hf, expectation_smul, expectation_smul, expectation_smul]
  ring

theorem covariance_one_sub (w : Ω → ℝ) (hw : ∑ z, w z = 1)
    (f g : (I → Ω) → ℝ) :
    covariance w (fun x => 1-f x) (fun x => 1-g x) = covariance w f g := by
  have hf : (fun x => (1-f x)*(1-g x)) = (fun x => (1-g x)-(f x-f x*g x)) := by
    funext x
    ring
  unfold covariance
  rw [hf]
  simp only [expectation_sub, expectation_const w hw]
  ring

/-- Unconditional covariance of the actual rarefaction curve. -/
theorem covariance_rarefiedPD (w : Ω → ℝ) (hw : ∑ z, w z = 1)
    (U : Finset I) (m k : ℕ) (hm : m ≤ U.card) (hk : k ≤ U.card)
    (edges : Finset E) (cuts : E → Finset Ω) (length : E → ℝ) :
    covariance w (rarefiedPD U m edges cuts length) (rarefiedPD U k edges cuts length) =
      ∑ e ∈ edges, ∑ f ∈ edges, length e * length f *
        (expectation w (fun x => meanAvoid U m (cuts e) x * meanAvoid U k (cuts f) x) -
          outsideMass w (cuts e)^m * outsideMass w (cuts f)^k) := by
  have hfm : rarefiedPD U m edges cuts length =
      (fun x => ∑ e ∈ edges, length e * (1-meanAvoid U m (cuts e) x)) := by
    funext x
    exact rarefiedPD_affine U m hm edges cuts length x
  have hfk : rarefiedPD U k edges cuts length =
      (fun x => ∑ e ∈ edges, length e * (1-meanAvoid U k (cuts e) x)) := by
    funext x
    exact rarefiedPD_affine U k hk edges cuts length x
  rw [hfm, hfk, covariance_sum_left]
  apply sum_congr rfl
  intro e he
  rw [covariance_sum_right]
  apply sum_congr rfl
  intro f hf
  rw [covariance_smul, covariance_one_sub w hw]
  unfold covariance
  rw [expected_meanAvoid w hw U m hm, expected_meanAvoid w hw U k hk]

/-- Main exact estimator; no edge-independence or tree-shape restriction is used. -/
theorem covarianceEstimate_unbiased (w : Ω → ℝ) (hw : ∑ z, w z = 1)
    (U : Finset I) (m k : ℕ) (hmk : m+k ≤ U.card)
    (edges : Finset E) (cuts : E → Finset Ω) (length : E → ℝ) :
    expectation w (covarianceEstimate U m k edges cuts length) =
      covariance w (rarefiedPD U m edges cuts length) (rarefiedPD U k edges cuts length) := by
  rw [covariance_rarefiedPD w hw U m k (by omega) (by omega)]
  unfold covarianceEstimate
  rw [expectation_sum]
  apply sum_congr rfl
  intro e he
  rw [expectation_sum]
  apply sum_congr rfl
  intro f hf
  rw [expectation_smul, expectation_sub, expected_disjointAvoid w hw U m k hmk]

/-- Variance is the equal-depth specialization. -/
theorem varianceEstimate_unbiased (w : Ω → ℝ) (hw : ∑ z, w z = 1)
    (U : Finset I) (m : ℕ) (hm : 2*m ≤ U.card)
    (edges : Finset E) (cuts : E → Finset Ω) (length : E → ℝ) :
    expectation w (covarianceEstimate U m m edges cuts length) =
      covariance w (rarefiedPD U m edges cuts length) (rarefiedPD U m edges cuts length) := by
  apply covarianceEstimate_unbiased w hw U m m (by omega)

/-- The arithmetic summand budget, not a bit-complexity claim. -/
theorem pair_table_term_count (edges : Finset E) (m : ℕ) :
    (∑ _e ∈ edges, ∑ _f ∈ edges, (range (m+1)).card) = edges.card^2*(m+1) := by
  simp [pow_two, Nat.mul_assoc]

end UnconditionalPD
