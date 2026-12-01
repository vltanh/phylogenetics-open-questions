import CherryBounds.Defs

namespace CherryBounds
noncomputable section
open Finset
universe u
variable {I : Type u} [Fintype I]

theorem likelihood_nonnegative (n : I → ℕ) {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) : 0 ≤ likelihood n p := by
  exact prod_nonneg fun i hi => pow_nonneg (hp i) _

theorem total_zero_counts {n : I → ℕ} (hn : countTotal n = 0) : ∀ i, n i = 0 := by
  intro i
  have hle : n i ≤ countTotal n := single_le_sum (fun j hj => Nat.zero_le _) (mem_univ i)
  omega

theorem likelihood_empty {n : I → ℕ} (hn : countTotal n = 0) (p : I → ℝ) :
    likelihood n p = 1 := by
  simp [likelihood, total_zero_counts hn]

theorem likelihood_scale (n : I → ℕ) (p : I → ℝ) (a : ℝ) :
    likelihood n (fun i => a*p i) = a^(countTotal n) * likelihood n p := by
  simp only [likelihood, mul_pow, prod_mul_distrib]
  rw [prod_pow_eq_pow_sum]
  rfl

/-- A finite likelihood upper certificate. Zero-count and zero-probability
categories are included, with the ordinary convention x^0=1. -/
theorem likelihood_score_certificate (n : I → ℕ) (p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hqpos : ∀ i, n i ≠ 0 → 0 < q i)
    (hscore : ∑ i, (n i:ℝ)*p i/q i ≤ (countTotal n:ℝ)) :
    likelihood n p ≤ likelihood n q := by
  classical
  by_cases hz : ∃ i, n i ≠ 0 ∧ p i = 0
  · obtain ⟨i, hni, hpi⟩ := hz
    have hzero : likelihood n p = 0 := by
      apply prod_eq_zero (mem_univ i)
      rw [hpi, zero_pow hni]
    rw [hzero]
    exact likelihood_nonnegative n hq
  have hppos : ∀ i, n i ≠ 0 → 0 < p i := by
    intro i hi
    exact lt_of_le_of_ne (hp i) (fun h => hz ⟨i,hi,h.symm⟩)
  have hpPow : ∀ i, 0 < p i ^ n i := by
    intro i
    by_cases hi : n i = 0
    · simp [hi]
    · exact pow_pos (hppos i hi) _
  have hqPow : ∀ i, 0 < q i ^ n i := by
    intro i
    by_cases hi : n i = 0
    · simp [hi]
    · exact pow_pos (hqpos i hi) _
  have hpL : 0 < likelihood n p := prod_pos fun i hi => hpPow i
  have hqL : 0 < likelihood n q := prod_pos fun i hi => hqPow i
  have ht : ∀ i, (n i:ℝ)*Real.log (p i) - (n i:ℝ)*Real.log (q i) ≤
      (n i:ℝ)*p i/q i - (n i:ℝ) := by
    intro i
    by_cases hi : n i = 0
    · simp [hi]
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (hppos i hi) (hqpos i hi))
      rw [Real.log_div (ne_of_gt (hppos i hi)) (ne_of_gt (hqpos i hi))] at hlog
      have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n i:ℝ) by positivity)
      simpa only [mul_sub, mul_div_assoc, mul_one] using hm
  have hs := sum_le_sum (s := (univ : Finset I)) (fun i hi => ht i)
  rw [sum_sub_distrib, sum_sub_distrib] at hs
  have hncast : (∑ i, (n i:ℝ)) = (countTotal n:ℝ) := by
    simp [countTotal]
  rw [hncast] at hs
  apply (Real.log_le_log_iff hpL hqL).1
  have hplog : Real.log (likelihood n p) = ∑ i, (n i:ℝ)*Real.log (p i) := by
    rw [likelihood, Real.log_prod (fun i hi => ne_of_gt (hpPow i))]
    simp_rw [Real.log_pow]
  have hqlog : Real.log (likelihood n q) = ∑ i, (n i:ℝ)*Real.log (q i) := by
    rw [likelihood, Real.log_prod (fun i hi => ne_of_gt (hqPow i))]
    simp_rw [Real.log_pow]
  rw [hplog, hqlog]
  linarith

end
end CherryBounds
