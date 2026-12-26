module

public import ColumnReliability.Symmetry

public section

open scoped BigOperators Classical

namespace ColumnReliability

private theorem attainable_zero (n : ℕ) : Attainable n 0 := by
  let P : Partition n := ⟨id, fun _ => ⟨le_rfl, rfl⟩⟩
  refine ⟨P, Finset.sum_eq_zero ?_⟩
  intro e _
  simp [P, pairMatch, e.prop.ne]

private theorem attainable_max {n : ℕ} (hn : 0 < n) : Attainable n (pairTotal n) := by
  let P : Partition n := ⟨fun _ => ⟨0, hn⟩, fun i => ⟨Nat.zero_le i, rfl⟩⟩
  refine ⟨P, ?_⟩
  simp [count, pairMatch, P, edge_card]

private theorem exists_mixture_parameter {lo value hi : ℝ} (hl : lo ≤ value) (hh : value ≤ hi) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ (1 - a) * lo + a * hi = value := by
  by_cases h : lo = hi
  · exact ⟨0, by norm_num, by norm_num, by linarith⟩
  · have hden : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne (hl.trans hh) h)
    refine ⟨(value - lo) / (hi - lo), div_nonneg (sub_nonneg.mpr hl) hden.le,
      (div_le_one hden).2 (by linarith), ?_⟩
    field_simp [hden.ne']
    ring

private theorem two_count_law {n x y : ℕ} {t : ℤ} (hn : 2 ≤ n)
    (hx : Attainable n x) (hy : Attainable n y) (p a : ℝ)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (ha : (1 - a) * x + a * y = (pairTotal n : ℝ) * p) :
    ∃ q : Law (Partition n), Compatible (fun _ : Edge n => p) q ∧
      expectation q (threshold t) = (1 - a) * (if t ≤ (x : ℤ) then 1 else 0) +
        a * (if t ≤ (y : ℤ) then 1 else 0) := by
  obtain ⟨q, hq, qth⟩ := attainable_uniform_law hn hx
  obtain ⟨r, hr, rth⟩ := attainable_uniform_law hn hy
  have hm : (pairTotal n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  refine ⟨mixedLaw q r a ha₀ ha₁, fun e => ?_, ?_⟩
  · rw [marginals, mixedExpectation]
    change (1 - a) * marginals q e + a * marginals r e = _
    rw [hq e, hr e]
    field_simp [hm]
    linarith
  · rw [mixedExpectation, qth, rth]

/-- The exact threshold range for compatible laws with equal pair marginals. -/
theorem equal_marginal_threshold {n a b : ℕ} {t : ℤ} (hn : 2 ≤ n)
    (ht : 1 ≤ t ∧ t ≤ (pairTotal n : ℤ)) (hcounts : AdjacentCounts n t a b)
    (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    EventRange (fun _ : Edge n => p) (threshold t)
      (max 0 (((pairTotal n : ℝ) * p - a) / ((pairTotal n : ℝ) - a)))
      (min 1 ((pairTotal n : ℝ) * p / b)) := by
  rcases hcounts with ⟨haAtt, hbAtt, ha, hb, haMax, hbMin⟩
  have hcounts' : AdjacentCounts n t a b := ⟨haAtt, hbAtt, ha, hb, haMax, hbMin⟩
  let m : ℝ := pairTotal n
  let μ := m * p
  let lo := max 0 ((μ - a) / (m - a))
  let hi := min 1 (μ / b)
  have hm₀ : 0 ≤ m := by positivity
  have hμ₀ : 0 ≤ μ := mul_nonneg hm₀ hp.1
  have hμ₁ : μ ≤ m := by dsimp [μ]; nlinarith [mul_nonneg hm₀ (sub_nonneg.mpr hp.2)]
  have hma : 0 < m - a := by
    apply sub_pos.mpr
    change (a : ℝ) < (pairTotal n : ℝ)
    exact_mod_cast (ha.trans_le ht.2)
  have hb₀ : 0 < (b : ℝ) := by exact_mod_cast (show (0 : ℤ) < (b : ℤ) by omega)
  have hz : ¬ t ≤ (0 : ℤ) := by omega
  have haa : ¬ t ≤ (a : ℤ) := by omega
  have lower : ∃ q, Compatible (fun _ : Edge n => p) q ∧ expectation q (threshold t) = lo := by
    by_cases h : μ ≤ a
    · obtain ⟨alpha, halpha₀, halpha₁, halpha⟩ := exists_mixture_parameter hμ₀ h
      obtain ⟨q, hq, hqer⟩ := two_count_law (t := t) hn (attainable_zero n) haAtt p alpha halpha₀ halpha₁ (by simpa only [Nat.cast_zero] using halpha)
      have hl : lo = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hma.le)
      exact ⟨q, hq, by simpa [hz, haa, hl] using hqer⟩
    · let alpha := (μ - a) / (m - a)
      have halpha₀ : 0 ≤ alpha := div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hma.le
      have halpha₁ : alpha ≤ 1 := (div_le_one hma).2 (sub_le_sub_right hμ₁ _)
      have halpha : (1 - alpha) * a + alpha * m = μ := by
        dsimp [alpha]
        field_simp [hma.ne']
        ring
      obtain ⟨q, hq, hqer⟩ := two_count_law (t := t) hn haAtt (attainable_max (by omega)) p alpha halpha₀ halpha₁ halpha
      have hl : lo = alpha := max_eq_right halpha₀
      exact ⟨q, hq, by simpa only [ite_eq_right haa, ite_eq_left ht.2, mul_zero, mul_one, zero_add, hl] using hqer⟩
  have upper : ∃ q, Compatible (fun _ : Edge n => p) q ∧ expectation q (threshold t) = hi := by
    by_cases h : (b : ℝ) ≤ μ
    · obtain ⟨alpha, halpha₀, halpha₁, halpha⟩ := exists_mixture_parameter h hμ₁
      obtain ⟨q, hq, hqer⟩ := two_count_law (t := t) hn hbAtt (attainable_max (by omega)) p alpha halpha₀ halpha₁ halpha
      have hh : hi = 1 := min_eq_left ((one_le_div hb₀).2 h)
      exact ⟨q, hq, by simpa [hb, ht.2, hh] using hqer⟩
    · let alpha := μ / b
      have halpha₀ : 0 ≤ alpha := div_nonneg hμ₀ hb₀.le
      have halpha₁ : alpha ≤ 1 := (div_le_one hb₀).2 (le_of_not_ge h)
      have halpha : (1 - alpha) * (0 : ℕ) + alpha * b = μ := by
        dsimp [alpha]
        field_simp [hb₀.ne']
        ring
      obtain ⟨q, hq, hqer⟩ := two_count_law (t := t) hn (attainable_zero n) hbAtt p alpha halpha₀ halpha₁ halpha
      have hh : hi = alpha := min_eq_right halpha₁
      exact ⟨q, hq, by simpa [hz, hb, hh] using hqer⟩
  intro z
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact equal_marginal_threshold_bounds ht hcounts' p q hq
  · intro hz
    change lo ≤ z ∧ z ≤ hi at hz
    obtain ⟨q, hq, hqer⟩ := lower
    obtain ⟨r, hr, hrer⟩ := upper
    obtain ⟨alpha, halpha₀, halpha₁, halpha⟩ := exists_mixture_parameter hz.1 hz.2
    refine ⟨mixedLaw q r alpha halpha₀ halpha₁, fun e => ?_, ?_⟩
    · rw [marginals, mixedExpectation]
      change (1 - alpha) * marginals q e + alpha * marginals r e = _
      rw [hq e, hr e]
      ring
    · rw [mixedExpectation, hqer, hrer]
      exact halpha

end ColumnReliability
