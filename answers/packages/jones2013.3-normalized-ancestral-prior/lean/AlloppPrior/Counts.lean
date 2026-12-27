import AlloppPrior.Basic

namespace AlloppPrior
open scoped BigOperators

private lemma choose_zero_count (n : ℕ) (hn : ¬ 2 ≤ n) : n.choose 2 = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)

/-- Exact generating function after enough steps to include every history. -/
theorem all_histories_pgf {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (z : ℝ) (fuel d t : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    stepPGF a theta z fuel d t = countPGF theta z t := by
  induction fuel generalizing d t with
  | zero =>
      have hD : d = 1 := by omega
      have hT : t = 0 := by omega
      subst d; subst t
      simp [stepPGF, countPGF]
  | succ fuel ih =>
      by_cases hs : d = 1 ∧ t = 0
      · rcases hs with ⟨rfl, rfl⟩
        simp [stepPGF, countPGF]
      have hq := (totalRate_pos ha htheta hd hs).ne'
      have hD : (d.choose 2 : ℝ) *
          (a / totalRate a theta d t * stepPGF a theta z fuel (d - 1) t) =
          (d.choose 2 : ℝ) * (a / totalRate a theta d t * countPGF theta z t) := by
        by_cases h2 : 2 ≤ d
        · rw [ih (d - 1) t (by omega) (by omega)]
        · simp [choose_zero_count d h2]
      have hT : (t.choose 2 : ℝ) *
          (2 / totalRate a theta d t * stepPGF a theta z fuel d (t - 1)) =
          (t.choose 2 : ℝ) * (2 / totalRate a theta d t * countPGF theta z (t - 1)) := by
        by_cases h2 : 2 ≤ t
        · rw [ih d (t - 1) hd (by omega)]
        · simp [choose_zero_count t h2]
      have hH : (t : ℝ) *
          (theta / totalRate a theta d t * z * stepPGF a theta z fuel (d + 2) (t - 1)) =
          (t : ℝ) * (theta / totalRate a theta d t * z * countPGF theta z (t - 1)) := by
        by_cases ht : t = 0
        · simp [ht]
        · rw [ih (d + 2) (t - 1) (by omega) (by omega)]
      simp only [stepPGF, if_neg hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hD, hT, hH]
      cases t with
      | zero =>
          simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, zero_mul,
            add_zero, countPGF, mul_one]
          have heq : totalRate a theta d 0 = a * (d.choose 2 : ℝ) := by
            simp [totalRate]
          rw [heq] at hq ⊢
          have hchoose := (mul_ne_zero_iff.mp hq).2
          field_simp [hchoose, ha.ne']
      | succ n =>
          have hn : (n : ℝ) + theta ≠ 0 := by positivity
          simp only [Nat.succ_sub_one, countPGF]
          generalize hrate : totalRate a theta d (n + 1) = q at hq ⊢
          field_simp [hq, hn]
          rw [← hrate]
          simp only [totalRate, Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
          ring

/-- The prior over all indexed histories is normalized, with no dimension-dependent unknown. -/
theorem history_normalized {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    stepPGF a theta 1 fuel d t = 1 := by
  rw [all_histories_pgf ha htheta 1 fuel d t hd hf]
  clear hf
  induction t with
  | zero => rfl
  | succ n ih =>
      have hn : (n : ℝ) + theta ≠ 0 := by positivity
      simp [countPGF, ih, hn]

/-- The independent-Bernoulli factorization is exact, including t = 0. -/
theorem hybrid_pgf_product (theta z : ℝ) (t : ℕ) :
    countPGF theta z t = ∏ i ∈ Finset.range t, ((i : ℝ) + theta * z) / ((i : ℝ) + theta) := by
  induction t with
  | zero => simp [countPGF]
  | succ n ih =>
      rw [countPGF, Finset.prod_range_succ, ih]
      ring

/-- The exact normalizing polynomial is positive for every allowed count. -/
theorem rising_pos {theta : ℝ} (htheta : 0 < theta) (n : ℕ) : 0 < rising theta n := by
  induction n with
  | zero => norm_num [rising]
  | succ n ih =>
      exact mul_pos (by positivity) ih

/-- Classical Ewens coefficients, here obtained as the origin-count law. -/
theorem countMass_stirling {theta : ℝ} (htheta : 0 < theta) (n h : ℕ) :
    countMass theta n h = (Nat.stirlingFirst n h : ℝ) * theta ^ h / rising theta n := by
  induction n generalizing h with
  | zero => cases h <;> simp [countMass, rising]
  | succ n ih =>
      have hn : (n : ℝ) + theta ≠ 0 := by positivity
      have hr : rising theta n ≠ 0 := (rising_pos htheta n).ne'
      cases h with
      | zero => simp [countMass, Nat.stirlingFirst_succ_zero]
      | succ h =>
          rw [countMass, ih, ih, Nat.stirlingFirst_succ_succ, rising]
          push_cast
          rw [pow_succ]
          field_simp [hn, hr]
          <;> ring

/-- The exact origin-count coefficients are independent of the diploid rate and count. -/
theorem all_histories_count {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t h : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    stepMass a theta fuel d t h = countMass theta t h := by
  induction fuel generalizing d t h with
  | zero =>
      have hD : d = 1 := by omega
      have hT : t = 0 := by omega
      subst d; subst t
      cases h <;> simp [stepMass, countMass]
  | succ fuel ih =>
      by_cases hs : d = 1 ∧ t = 0
      · rcases hs with ⟨rfl, rfl⟩
        cases h <;> simp [stepMass, countMass]
      have hq := (totalRate_pos ha htheta hd hs).ne'
      have hD : (d.choose 2 : ℝ) *
          (a / totalRate a theta d t * stepMass a theta fuel (d - 1) t h) =
          (d.choose 2 : ℝ) * (a / totalRate a theta d t * countMass theta t h) := by
        by_cases h2 : 2 ≤ d
        · rw [ih (d - 1) t h (by omega) (by omega)]
        · simp [choose_zero_count d h2]
      have hT : (t.choose 2 : ℝ) *
          (2 / totalRate a theta d t * stepMass a theta fuel d (t - 1) h) =
          (t.choose 2 : ℝ) * (2 / totalRate a theta d t * countMass theta (t - 1) h) := by
        by_cases h2 : 2 ≤ t
        · rw [ih d (t - 1) h hd (by omega)]
        · simp [choose_zero_count t h2]
      have hH : (t : ℝ) *
          (theta / totalRate a theta d t *
            if h = 0 then 0 else stepMass a theta fuel (d + 2) (t - 1) (h - 1)) =
          (t : ℝ) * (theta / totalRate a theta d t *
            if h = 0 then 0 else countMass theta (t - 1) (h - 1)) := by
        by_cases ht : t = 0
        · simp [ht]
        · by_cases hh : h = 0
          · simp [hh]
          · rw [ih (d + 2) (t - 1) (h - 1) (by omega) (by omega)]
      simp only [stepMass, if_neg hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hD, hT, hH]
      cases t with
      | zero =>
          simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, zero_mul, add_zero]
          have heq : totalRate a theta d 0 = a * (d.choose 2 : ℝ) := by simp [totalRate]
          rw [heq] at hq ⊢
          have hchoose := (mul_ne_zero_iff.mp hq).2
          field_simp [hchoose, ha.ne']
          <;> ring
      | succ n =>
          have hn : (n : ℝ) + theta ≠ 0 := by positivity
          cases h with
          | zero =>
              cases n <;> simp [countMass]
          | succ h =>
              simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one, countMass]
              generalize hrate : totalRate a theta d (n + 1) = q at hq ⊢
              field_simp [hq, hn]
              rw [← hrate]
              simp only [totalRate, Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
              ring

theorem countMass_nonneg {theta : ℝ} (htheta : 0 < theta) (n h : ℕ) :
    0 ≤ countMass theta n h := by
  induction n generalizing h with
  | zero => cases h <;> simp [countMass]
  | succ n ih =>
      cases h with
      | zero => simp [countMass]
      | succ h =>
          simp only [countMass]
          exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg n) (ih (h + 1)))
            (mul_nonneg htheta.le (ih h))) (by positivity)

/-- Every possible nonempty origin count has positive mass, permitting exact retargeting. -/
theorem countMass_pos {theta : ℝ} (htheta : 0 < theta) (n h : ℕ)
    (hh : 1 ≤ h) (hhn : h ≤ n) : 0 < countMass theta n h := by
  induction n generalizing h with
  | zero => omega
  | succ n ih =>
      cases h with
      | zero => omega
      | succ h =>
          have hn : 0 < (n : ℝ) + theta := by positivity
          rw [countMass]
          apply div_pos _ hn
          by_cases hz : h = 0
          · subst h
            by_cases hn0 : n = 0
            · subst n
              simpa [countMass] using htheta
            · have hnp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
              have hp := ih 1 (by omega) (by omega)
              exact add_pos_of_pos_of_nonneg (mul_pos hnp hp)
                (mul_nonneg htheta.le (countMass_nonneg htheta n 0))
          · have hp := ih h (by omega) (by omega)
            exact add_pos_of_nonneg_of_pos
              (mul_nonneg (Nat.cast_nonneg n) (countMass_nonneg htheta n (h + 1)))
              (mul_pos htheta hp)


/-- No more origins than sampled tetraploids can occur. -/
theorem countMass_eq_zero_of_gt {theta : ℝ} (htheta : 0 < theta) (n h : ℕ)
    (hh : n < h) : countMass theta n h = 0 := by
  rw [countMass_stirling htheta, Nat.stirlingFirst_eq_zero_of_lt hh]
  simp

/-- The no-tetraploid boundary has exactly zero origins. -/
theorem countMass_empty (theta : ℝ) : countMass theta 0 0 = 1 := rfl

/-- The displayed formula is exactly the integrated mass of all histories with H = h. -/
theorem exact_hybrid_count {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t h : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    stepMass a theta fuel d t h =
      (Nat.stirlingFirst t h : ℝ) * theta ^ h / rising theta t := by
  rw [all_histories_count ha htheta fuel d t h hd hf, countMass_stirling htheta]

end AlloppPrior
