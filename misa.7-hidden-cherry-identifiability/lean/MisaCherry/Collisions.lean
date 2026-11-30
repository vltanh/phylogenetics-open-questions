import MisaCherry.Main

open scoped BigOperators

namespace MisaCherry

private theorem moment_distribute (u a b : ℝ) (j : ℕ) :
    moment u a b j = (u * a) ^ j + (u * b) ^ j - (u * (a * b)) ^ j := by
  simp only [moment, mul_pow]
  ring

private theorem lower_moment {j : ℕ} (hj : 0 < j) :
    moment (2 / 5 : ℝ) (19 / 20) (81 / 95) j <
      moment (9 / 10 : ℝ) (9 / 10) (9 / 10) j := by
  have hsmall := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 162 / 475)
    (by norm_num : (162 / 475 : ℝ) ≤ 19 / 50) j
  have hnonneg : (0 : ℝ) ≤ (81 / 250) ^ j := by positivity
  have htwo : (2 : ℝ) ≤ 2 ^ j := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    have hi : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith
  have hdouble : 2 * (19 / 50 : ℝ) ^ j ≤ (19 / 25 : ℝ) ^ j := by
    calc
      2 * (19 / 50 : ℝ) ^ j ≤ 2 ^ j * (19 / 50 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = (19 / 25 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  have hstrict : (19 / 25 : ℝ) ^ j < (81 / 100 : ℝ) ^ j :=
    (pow_lt_pow_iff_left₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hj)).mpr (by norm_num)
  have hlast := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 729 / 1000)
    (by norm_num : (729 / 1000 : ℝ) ≤ 81 / 100) j
  norm_num [moment_distribute] at *
  linarith

private theorem upper_moment (j : ℕ) :
    moment (9 / 10 : ℝ) (9 / 10) (9 / 10) j ≤
      moment (9 / 10 : ℝ) (19 / 20) (81 / 95) j := by
  have hp : (19 / 20 : ℝ) ^ j * (81 / 95 : ℝ) ^ j = ((9 / 10 : ℝ) ^ j) ^ 2 := by
    calc
      (19 / 20 : ℝ) ^ j * (81 / 95 : ℝ) ^ j = ((19 / 20 : ℝ) * (81 / 95)) ^ j := by rw [mul_pow]
      _ = ((9 / 10 : ℝ) ^ 2) ^ j := by norm_num
      _ = ((9 / 10 : ℝ) ^ j) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have ha : (0 : ℝ) ≤ (19 / 20) ^ j := by positivity
  have hb : (0 : ℝ) ≤ (81 / 95) ^ j := by positivity
  have hs : (0 : ℝ) ≤ (9 / 10) ^ j := by positivity
  have ham : 2 * (9 / 10 : ℝ) ^ j ≤ (19 / 20 : ℝ) ^ j + (81 / 95 : ℝ) ^ j := by
    nlinarith [sq_nonneg ((19 / 20 : ℝ) ^ j - (81 / 95 : ℝ) ^ j)]
  have hweight : (0 : ℝ) ≤ (9 / 10) ^ j := by positivity
  have hh := mul_le_mul_of_nonneg_left ham hweight
  norm_num [moment] at *
  linarith

private theorem response_lt_of_moments {k : ℕ} (hk : 0 < k)
    {u a b v c d z : ℝ} (h : Admissible u a b) (hz : 0 < z)
    (hp : a * b = c * d)
    (hm : ∀ j ≤ k, moment u a b j ≤ moment v c d j)
    (hm1 : moment u a b 1 < moment v c d 1) :
    response k u a b z < response k v c d z := by
  have hp' := admissible_product h
  have hD := denominator_pos k hp'.1.le hp'.2
  rw [← profile_eval, ← profile_eval]
  simp only [profile, Polynomial.eval_finsetSum, Polynomial.eval_monomial, coefficient, ← hp]
  apply Finset.sum_lt_sum
  · intro j hj
    have hfactor : (0 : ℝ) ≤ 2 / denominator k (a * b) * (k.choose j : ℝ) * 3 ^ j := by
      positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hm j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) hfactor) (pow_nonneg hz.le _)
  · refine ⟨1, by simpa using hk, ?_⟩
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hfactor : (0 : ℝ) < 2 / denominator k (a * b) * (k.choose 1 : ℝ) * 3 ^ 1 := by
      simpa using mul_pos (mul_pos (div_pos (by norm_num) hD) hkR) (by norm_num : (0 : ℝ) < 3)
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hm1 hfactor) (by simpa using hz)

/-- Paper Theorem 6: every k has two distinct positive cherries indistinguishable
at one positive radius. That radius can occur at arbitrarily many reference leaves. -/
theorem equal_radius_collision (k : ℕ) (hk : 0 < k) :
    ∃ u : ℝ, 2 / 5 < u ∧ u < 9 / 10 ∧
      Admissible u (19 / 20) (81 / 95) ∧
      ¬ SameCherry (9 / 10) (9 / 10) (9 / 10) u (19 / 20) (81 / 95) ∧
      response k u (19 / 20) (81 / 95) (9 / 10) =
        response k (9 / 10) (9 / 10) (9 / 10) (9 / 10) := by
  have hlow : response k (2 / 5) (19 / 20) (81 / 95) (9 / 10) <
      response k (9 / 10) (9 / 10) (9 / 10) (9 / 10) := by
    apply response_lt_of_moments hk (by norm_num [Admissible]) (by norm_num)
      (by norm_num)
    · intro j hj
      by_cases hj0 : j = 0
      · simp [hj0, moment]
      · exact (lower_moment (Nat.pos_of_ne_zero hj0)).le
    · exact lower_moment (by norm_num)
  have hhigh : response k (9 / 10) (9 / 10) (9 / 10) (9 / 10) <
      response k (9 / 10) (19 / 20) (81 / 95) (9 / 10) := by
    apply response_lt_of_moments hk (by norm_num [Admissible]) (by norm_num)
      (by norm_num)
    · intro j hj
      exact upper_moment j
    · norm_num [moment]
  have hc : ContinuousOn (fun u : ℝ => response k u (19 / 20) (81 / 95) (9 / 10))
      (Set.Icc (2 / 5) (9 / 10)) := by
    unfold response
    fun_prop
  obtain ⟨u, hu, heq⟩ := intermediate_value_Icc (by norm_num : (2 / 5 : ℝ) ≤ 9 / 10)
    hc ⟨hlow.le, hhigh.le⟩
  have huL : 2 / 5 < u := by
    rcases hu.1.eq_or_lt with h | h
    · subst u
      exact False.elim (ne_of_lt hlow heq)
    · exact h
  have huU : u < 9 / 10 := by
    rcases hu.2.eq_or_lt with h | h
    · subst u
      exact False.elim (ne_of_lt hhigh heq.symm)
    · exact h
  refine ⟨u, huL, huU, ?_, ?_, heq⟩
  · norm_num [Admissible]
    constructor <;> linarith
  · intro hs
    rcases hs.2 with h | h <;> norm_num at h

theorem attenuation_branchLength {x : ℝ} (hx : 0 < x) :
    attenuation (branchLength x) = x := by
  unfold attenuation branchLength
  rw [show -4 * (-(3 / 4 : ℝ) * Real.log x) / 3 = Real.log x by ring]
  exact Real.exp_log hx

theorem branchLength_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    0 < branchLength x := by
  have hh := Real.log_neg hx hx1
  unfold branchLength
  linarith

private theorem branchLength_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    branchLength (x * y) = branchLength x + branchLength y := by
  unfold branchLength
  rw [Real.log_mul (ne_of_gt hx) (ne_of_gt hy)]
  ring

/-- Paper Theorem 6: all constructed cherries satisfy the source's divergence bound. -/
theorem source_region {u : ℝ} (hu : 2 / 5 ≤ u) :
    branchLength (9 / 10) + branchLength u +
      branchLength (19 / 20) + branchLength (81 / 95) < 1 := by
  have hu0 : 0 < u := by linarith
  have hp : (0 : ℝ) < (9 / 10) * u * (19 / 20) * (81 / 95) := by positivity
  have hprod : (729 / 2500 : ℝ) ≤ (9 / 10) * u * (19 / 20) * (81 / 95) := by
    nlinarith
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) 4
  norm_num [Finset.sum_range_succ] at he
  have hepos := Real.exp_pos (4 / 3 : ℝ)
  have hsmall : Real.exp (-(4 / 3 : ℝ)) < (729 / 2500 : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_lt_iff₀ hepos).mpr
    nlinarith
  have hlog := (Real.lt_log_iff_exp_lt hp).mpr (lt_of_lt_of_le hsmall hprod)
  have hlength : branchLength ((9 / 10 : ℝ) * u * (19 / 20) * (81 / 95)) < 1 := by
    unfold branchLength
    linarith
  rw [branchLength_mul (x := (9 / 10 : ℝ) * u * (19 / 20)) (y := (81 / 95 : ℝ))
      (by positivity) (by norm_num),
    branchLength_mul (x := (9 / 10 : ℝ) * u) (y := (19 / 20 : ℝ))
      (by positivity) (by norm_num),
    branchLength_mul (x := (9 / 10 : ℝ)) (y := u) (by norm_num) hu0] at hlength
  exact hlength

theorem baseline_source_region : 4 * branchLength (9 / 10) < 1 := by
  have h := source_region (u := (9 / 10 : ℝ)) (by norm_num)
  have hp : branchLength (19 / 20) + branchLength (81 / 95) =
      branchLength (9 / 10) + branchLength (9 / 10) := by
    rw [← branchLength_mul (x := (19 / 20 : ℝ)) (y := (81 / 95 : ℝ))
      (by norm_num) (by norm_num),
      ← branchLength_mul (x := (9 / 10 : ℝ)) (y := (9 / 10 : ℝ))
      (by norm_num) (by norm_num)]
    norm_num
  linarith [hp]

theorem unequal_constituent_distances (r t : ℝ) :
    r + t + branchLength (19 / 20) ≠ r + t + branchLength (81 / 95) := by
  intro h
  have heq : branchLength (19 / 20) = branchLength (81 / 95) := by linarith
  have hvalue := congrArg attenuation heq
  rw [attenuation_branchLength (by norm_num), attenuation_branchLength (by norm_num)] at hvalue
  norm_num at hvalue

/-- The arbitrary-size vector result is about actual observations, not only a
surrogate score. Each reference is at the same strictly positive distance. -/
theorem arbitrarily_many_references (k : ℕ) (hk : 0 < k) (n : ℕ) :
    ∃ u : ℝ, 2 / 5 < u ∧ u < 9 / 10 ∧
      ¬ SameCherry (9 / 10) (9 / 10) (9 / 10) u (19 / 20) (81 / 95) ∧
      (∀ i : Fin n, observation k u (19 / 20) (81 / 95) (9 / 10) =
        observation k (9 / 10) (9 / 10) (9 / 10) (9 / 10)) ∧
      branchLength (9 / 10) + branchLength u +
        branchLength (19 / 20) + branchLength (81 / 95) < 1 := by
  obtain ⟨u, hu, hu', ha, hne, heq⟩ := equal_radius_collision k hk
  refine ⟨u, hu, hu', hne, ?_, source_region hu.le⟩
  intro i
  unfold observation
  rw [heq]

end MisaCherry
