module

public import CalibratedGap.Product
public import CalibratedGap.CoinDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

variable {R : ℕ}

lemma tossNorm (p : ℝ) : ∑ w : Fin R → Bool, toss p w = 1 := by
  unfold toss joint
  rw [← Fintype.prod_sum]
  simp [coin]

lemma weightedHit (p : ℝ) (i : Fin R) (F : (Fin R → Bool) → ℝ)
    (hF : ∀ y : Rest (fun _ => Bool) i, F (join i true y) = F (join i false y)) :
    (∑ w, toss p w * (hit (w i) * F w)) = p * ∑ w, toss p w * F w := by
  unfold toss
  rw [splitProduct _ _ i, splitProduct _ F i, mul_sum]
  apply sum_congr rfl
  intro y _
  simp [coin, hit, joinSelf, hF]
  ring

lemma bitMean (p : ℝ) (i : Fin R) :
    ∑ w : Fin R → Bool, toss p w * hit (w i) = p := by
  simpa only [mul_one,tossNorm] using weightedHit p i (fun _ => 1) (fun _ => rfl)

/-- `prop:reuse` Conditional first and second moments of replicate indicators. -/
theorem bitProduct (p : ℝ) (i j : Fin R) :
    (∑ w : Fin R → Bool, toss p w * (hit (w i)*hit (w j))) =
      p^2 + (if i = j then p*(1-p) else 0) := by
  by_cases h : i = j
  · subst j
    have he (b : Bool) : hit b * hit b = hit b := by cases b <;> simp [hit]
    simp only [he,bitMean,↓reduceIte]
    ring
  · rw [weightedHit p i (fun w => hit (w j)) (by
        intro y
        simp only [joinOther _ _ _ _ (Ne.symm h)]),bitMean,ite_eq_right h]
    ring

lemma fractionMean (p : ℝ) (hr : 0 < R) :
    (∑ w : Fin R → Bool, toss p w * fraction w) = p := by
  have hn : (R:ℝ) ≠ 0 := by positivity
  simp only [fraction, ← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]
  simp [bitMean,hn]

lemma fractionSecond (p : ℝ) (hr : 0 < R) :
    (∑ w : Fin R → Bool, toss p w * (fraction w)^2) = p^2 + p*(1-p)/(R:ℝ) := by
  have hn : (R:ℝ) ≠ 0 := by positivity
  have e (w : Fin R → Bool) : fraction w ^ 2 =
      (∑ i, ∑ j, hit (w i)*hit (w j)) / (R:ℝ)^2 := by
    unfold fraction
    rw [div_pow, sq (∑ i, hit (w i))]
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
  simp only [e, ← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]
  have hh (i : Fin R) : (∑ w : Fin R → Bool, ∑ j, toss p w * (hit (w i)*hit (w j))) =
      (R:ℝ)*p^2 + p*(1-p) := by
    rw [sum_comm]
    simp [bitProduct, sum_add_distrib]
  simp only [hh, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma around (p m : ℝ) (hr : 0 < R) :
    (∑ w : Fin R → Bool, toss p w * (fraction w-m)^2) = p*(1-p)/(R:ℝ) + (p-m)^2 := by
  have e (w : Fin R → Bool) : toss p w * (fraction w-m)^2 =
      toss p w * (fraction w)^2 - toss p w * fraction w * (2*m) + toss p w * m^2 := by ring
  simp only [e, sum_add_distrib,sum_sub_distrib, ← sum_mul, fractionMean p hr,
    fractionSecond p hr,tossNorm]
  ring

variable {Ω : Type} [Fintype Ω]

lemma averageMean (μ p : Ω → ℝ) (hr : 0 < R) :
    (∑ v : Ω × (Fin R → Bool), action μ p v * fraction v.2) = ∑ w, μ w * p w := by
  rw [Fintype.sum_prod_type]
  simp only [action,mul_assoc, ← mul_sum, fractionMean _ hr]

/-- `prop:reuse` Covariance between distinct resampled successes equals the bank variance of their conditional chance. -/
theorem indicatorCovariance (μ p : Ω → ℝ) (hnorm : ∑ w, μ w = 1)
    (i j : Fin R) (h : i ≠ j) :
    (∑ v : Ω × (Fin R → Bool), action μ p v * (hit (v.2 i)*hit (v.2 j))) -
      (∑ v : Ω × (Fin R → Bool), action μ p v * hit (v.2 i)) *
      (∑ v : Ω × (Fin R → Bool), action μ p v * hit (v.2 j)) = variance μ p := by
  simp only [Fintype.sum_prod_type,action,mul_assoc, ← mul_sum,bitProduct,bitMean,
    ite_eq_right h,add_zero,variance]
  let m := ∑ w, μ w * p w
  have e (w) : μ w * (p w - m)^2 = μ w * p w ^ 2 - μ w*p w*(2*m) + μ w*m^2 := by ring
  change _ - m*m = ∑ w, μ w * (p w - m)^2
  simp only [e,sum_add_distrib,sum_sub_distrib,← sum_mul,hnorm]
  unfold m
  ring

/-- `prop:reuse` The unconditional variance includes a term that remains under arbitrarily many resamples. -/
theorem bank_reuse_variance {Ω : Type} [Fintype Ω] {R : ℕ}
    (hR : 0 < R) (μ p : Ω → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (hnorm : ∑ w, μ w = 1) (hp : ∀ w, p w ∈ Set.Icc (0 : ℝ) 1) :
    let outcomes := Ω × (Fin R → Bool)
    let joint : outcomes → ℝ := fun pair => μ pair.1 *
      ∏ i : Fin R, if pair.2 i then p pair.1 else 1 - p pair.1
    let fraction : outcomes → ℝ := fun pair =>
      (∑ i : Fin R, if pair.2 i then 1 else 0) / (R : ℝ)
    variance joint fraction =
      (∑ w, μ w * p w * (1 - p w)) / (R : ℝ) + variance μ p := by
  have _ := hμ
  have _ := hnorm
  have _ := hp
  change variance (action μ p) (fun v : Ω × (Fin R → Bool) => fraction v.2) = _
  unfold variance
  rw [averageMean _ _ hR,Fintype.sum_prod_type]
  simp only [action,mul_assoc, ← mul_sum, around _ _ hR]
  rw [sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  ring

/-- `thm:impossible` A null allowing every point mass forces the conditional rejection chance below the nominal level. -/
theorem pointMassLimit [DecidableEq Ω] (reject : Ω → ℝ) (α : ℝ)
    (h : ∀ x, (∑ y, spike x y * reject y) ≤ α) (w : Ω) :
    reject w ≤ α := by
  simpa [spike, ite_mul] using h w

end CalibratedGap
