import SubdivisionClosure.Kernels

namespace SubdivisionClosure

/-- The positive geometric grid has mesh at most `1-r`, including its limiting zero. -/
theorem geometric_grid {r t ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hε : 1 - r < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ |r ^ m - t| < ε := by
  have heps : 0 < ε := by linarith
  by_cases ht : t = 0
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one heps hr1
    refine ⟨n + 1, by omega, ?_⟩
    rw [ht, sub_zero, abs_of_nonneg (pow_nonneg hr0.le _)]
    exact (pow_le_pow_of_le_one hr0.le hr1.le (show n ≤ n + 1 by omega)).trans_lt hn
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have hex : ∃ m : ℕ, r ^ m < t := exists_pow_lt_of_lt_one htpos hr1
    let m := Nat.find hex
    have hm : r ^ m < t := Nat.find_spec hex
    have hm1 : 1 ≤ m := by
      by_contra h
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero] at hm
      linarith
    have hprev : t ≤ r ^ (m - 1) := by
      exact le_of_not_gt (Nat.find_min hex (show m - 1 < m by omega))
    have hstep : r ^ m = r ^ (m - 1) * r := by
      calc
        r ^ m = r ^ ((m - 1) + 1) := by congr 1; omega
        _ = _ := pow_succ _ _
    have hgap : r ^ (m - 1) * (1 - r) ≤ 1 - r := by
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hr0.le hr1.le)
        (sub_nonneg.mpr hr1.le)).trans_eq (one_mul _)
    refine ⟨m, hm1, ?_⟩
    rw [abs_of_nonpos (by linarith : r ^ m - t ≤ 0)]
    nlinarith

theorem neg_even_power (r : ℝ) (n : ℕ) : (-r) ^ (2 * n) = r ^ (2 * n) := by
  rw [pow_mul, pow_mul]
  congr 1
  ring

theorem neg_odd_power (r : ℝ) (n : ℕ) : (-r) ^ (2 * n + 1) = -(r ^ (2 * n + 1)) := by
  rw [pow_succ, neg_even_power, pow_succ]
  ring

/-- Both parity grids approximate the whole symmetric spectral interval. -/
theorem signed_grid {r t ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ht0 : -1 ≤ t) (ht1 : t ≤ 1) (hε : 3 * (1 - r) < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ |(-r) ^ m - t| < ε := by
  have hr20 : 0 < r ^ 2 := pow_pos hr0 _
  have hr21 : r ^ 2 < 1 := by nlinarith
  have hmesh : 1 - r ^ 2 < ε - (1 - r) := by nlinarith [sq_nonneg (1 - r)]
  by_cases ht : 0 ≤ t
  · obtain ⟨n, hn, he⟩ := geometric_grid hr20 hr21 ht ht1 hmesh
    refine ⟨2 * n, by omega, ?_⟩
    rw [neg_even_power, pow_mul]
    linarith
  · have htpos : 0 ≤ -t := by linarith
    obtain ⟨n, hn, he⟩ := geometric_grid hr20 hr21 htpos (by linarith) hmesh
    have he' : |r ^ (2 * n) - (-t)| < ε - (1 - r) := by
      simpa only [pow_mul] using he
    have hstep : |r ^ (2 * n + 1) - r ^ (2 * n)| ≤ 1 - r := by
      rw [pow_succ, show r ^ (2 * n) * r - r ^ (2 * n) =
        -(r ^ (2 * n) * (1 - r)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (pow_nonneg hr0.le _) (by linarith))]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hr0.le hr1.le)
        (by linarith : 0 ≤ 1 - r)).trans_eq (one_mul _)
    have htri := abs_sub_le (r ^ (2 * n + 1)) (r ^ (2 * n)) (-t)
    refine ⟨2 * n + 1, by omega, ?_⟩
    rw [neg_odd_power, show -(r ^ (2 * n + 1)) - t =
      -(r ^ (2 * n + 1) - (-t)) by ring, abs_neg]
    linarith

theorem small_positive_power {lam ε : ℝ} (hlam : |lam| < 1) (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ |lam ^ m| < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hlam
  refine ⟨n + 1, by omega, ?_⟩
  rw [abs_pow]
  exact (pow_le_pow_of_le_one (abs_nonneg lam) hlam.le (show n ≤ n + 1 by omega)).trans_lt hn

theorem classified_approximable {E : Type*} {M : E → Kernel}
    (h : Classified M) : Approximable M := by
  classical
  obtain ⟨p, hp0, hp1, t, hM, hcases⟩ := h
  intro ε hε
  rcases hcases with hpositive | hsym | ⟨lam, hadm, hl, hu, hdiscrete⟩
  · let δ := min (ε / 4) (1 / 4)
    let r := 1 - δ
    have hd0 : 0 < δ := lt_min (by linarith) (by norm_num)
    have hd1 : δ ≤ 1 / 4 := min_le_right _ _
    have hde : δ ≤ ε / 4 := min_le_left _ _
    have hr0 : 0 < r := by dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hex : ∀ e, ∃ m : ℕ, 1 ≤ m ∧ |r ^ m - t e| < ε := by
      intro e
      exact geometric_grid hr0 hr1 (hpositive e).1 (hpositive e).2 (by dsimp [r]; linarith)
    choose m hm he using hex
    refine ⟨spectral p r, admissible_stochastic (admissible_nonnegative hp0 hp1 hr0.le hr1.le),
      m, hm, ?_⟩
    intro e
    rw [spectral_power, hM e]
    exact spectral_close hp0 hp1 (he e)
  · obtain ⟨hp, ht⟩ := hsym
    subst p
    let δ := min (ε / 8) (1 / 4)
    let r := 1 - δ
    have hd0 : 0 < δ := lt_min (by linarith) (by norm_num)
    have hd1 : δ ≤ 1 / 4 := min_le_right _ _
    have hde : δ ≤ ε / 8 := min_le_left _ _
    have hr0 : 0 < r := by dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hex : ∀ e, ∃ m : ℕ, 1 ≤ m ∧ |(-r) ^ m - t e| < ε := by
      intro e
      exact signed_grid hr0 hr1 (ht e).1 (ht e).2 (by dsimp [r]; linarith)
    choose m hm he using hex
    refine ⟨spectral (1 / 2) (-r),
      admissible_stochastic (admissible_symmetric (by linarith) (by linarith)), m, hm, ?_⟩
    intro e
    rw [spectral_power, hM e]
    exact spectral_close (by norm_num) (by norm_num) (he e)
  · have hlamabs : |lam| < 1 := abs_lt.2 ⟨hl, by linarith⟩
    have hex : ∀ e, ∃ m : ℕ, 1 ≤ m ∧ |lam ^ m - t e| < ε := by
      intro e
      rcases hdiscrete e with hz | ⟨m, hm, he⟩
      · obtain ⟨m, hm, he⟩ := small_positive_power hlamabs hε
        exact ⟨m, hm, by simpa [hz] using he⟩
      · exact ⟨m, hm, by simpa [he] using hε⟩
    choose m hm he using hex
    refine ⟨spectral p lam, admissible_stochastic hadm, m, hm, ?_⟩
    intro e
    rw [spectral_power, hM e]
    exact spectral_close hp0 hp1 (he e)

end SubdivisionClosure
