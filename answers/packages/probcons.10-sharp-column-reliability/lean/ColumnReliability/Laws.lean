module

public import ColumnReliability.Defs

public section

open scoped BigOperators Classical

namespace ColumnReliability

/-- Pair counts are linear in the pair marginals. -/
theorem pair_count_expectation {n : ℕ} (p : Edge n → ℝ)
    (q : Law (Partition n)) (h : Compatible p q) :
    expectation q (fun P => count P) = ∑ e, p e := by
  simp only [expectation, count, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun e _ => h e)

theorem edge_card (n : ℕ) : Fintype.card (Edge n) = pairTotal n := by
  classical
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]
  rfl

theorem count_le_total {n : ℕ} (P : Partition n) : count P ≤ pairTotal n := calc
  _ ≤ ∑ _e : Edge n, 1 := Finset.sum_le_sum (fun e _ => by unfold pairMatch; split_ifs <;> omega)
  _ = _ := by simp [edge_card]

noncomputable def mixedLaw {α : Type} [Fintype α] (q r : Law α)
    (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : Law α := by
  refine ⟨fun x => (1 - a) * q.weight x + a * r.weight x, ?_, ?_⟩
  · intro x
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (q.nonneg x)) (mul_nonneg h0 (r.nonneg x))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, q.total, r.total]
    ring

theorem mixedExpectation {α : Type} [Fintype α] (q r : Law α)
    (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (f : α → ℝ) :
    expectation (mixedLaw q r a h0 h1) f = (1 - a) * expectation q f + a * expectation r f := by
  simp only [expectation, mixedLaw, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

/-- A compatible finite-law payoff has attained lower and upper endpoints and fills their interval. -/
theorem sharp_attained_range {n : ℕ} (p : Edge n → ℝ) (h : Coherent p) (f : Partition n → ℝ) :
    ∃ qlo qhi : Law (Partition n), Compatible p qlo ∧ Compatible p qhi ∧
      EventRange p f (expectation qlo f) (expectation qhi f) := by
  classical
  let cube : Set (Partition n → ℝ) := Set.Icc (fun _ => 0) (fun _ => 1)
  let score (g : Partition n → ℝ) (w : Partition n → ℝ) := ∑ i, w i * g i
  let constraints : Set (Partition n → ℝ) :=
    {w | (∑ i, w i) = 1} ∩ ⋂ e : Edge n, {w | score (fun P => pairMatch P e) w = p e}
  let S := cube ∩ constraints
  have hcont (g : Partition n → ℝ) : Continuous (score g) := by
    unfold score
    fun_prop
  have hclosed : IsClosed constraints := by
    apply IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
    exact isClosed_iInter (fun e => isClosed_eq (hcont _) continuous_const)
  have hcompact : IsCompact S := isCompact_Icc.inter_right hclosed
  have feasible (q : Law (Partition n)) (hq : Compatible p q) : q.weight ∈ S := by
    refine ⟨⟨q.nonneg, ?_⟩, q.total, ?_⟩
    · intro P
      change q.weight P ≤ 1
      rw [← q.total]
      exact Finset.single_le_sum (fun x _ => q.nonneg x) (Finset.mem_univ P)
    · exact Set.mem_iInter.mpr hq
  obtain ⟨q, hq⟩ := h
  have nonempty : S.Nonempty := ⟨q.weight, feasible q hq⟩
  obtain ⟨lo, hlo, low⟩ := hcompact.exists_isMinOn nonempty (hcont f).continuousOn
  obtain ⟨hi, hhi, high⟩ := hcompact.exists_isMaxOn nonempty (hcont f).continuousOn
  let qlo : Law (Partition n) := ⟨lo, hlo.1.1, hlo.2.1⟩
  let qhi : Law (Partition n) := ⟨hi, hhi.1.1, hhi.2.1⟩
  have hqlo : Compatible p qlo := Set.mem_iInter.mp hlo.2.2
  have hqhi : Compatible p qhi := Set.mem_iInter.mp hhi.2.2
  refine ⟨qlo, qhi, hqlo, hqhi, fun y => ?_⟩
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨low (feasible r hr), high (feasible r hr)⟩
  · rintro ⟨hy₁, hy₂⟩
    rcases eq_or_lt_of_le hy₁ with hye | hy₁
    · exact ⟨qlo, hqlo, hye⟩
    let a := (y - expectation qlo f) / (expectation qhi f - expectation qlo f)
    have hden : 0 < expectation qhi f - expectation qlo f := sub_pos.mpr (hy₁.trans_le hy₂)
    have h0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hy₁.le) hden.le
    have h1 : a ≤ 1 := by
      apply (div_le_one hden).2
      linarith
    refine ⟨mixedLaw qlo qhi a h0 h1, ?_, ?_⟩
    · intro e
      rw [marginals, mixedExpectation]
      change (1 - a) * marginals qlo e + a * marginals qhi e = _
      rw [hqlo e, hqhi e]
      ring
    · rw [mixedExpectation]
      dsimp [a]
      field_simp [hden.ne']
      ring

/-- A separated edge crosses the cut of each of its two labelled blocks. -/
theorem partition_separation_by_cuts {n : ℕ} (P : Partition n) (e : Edge n) :
    1 - (pairMatch P e : ℝ) = (1 / 2 : ℝ) * ∑ i ∈ blockLabels P, separates (block P i) e := by
  classical
  let a := P.val e.val.1
  let b := P.val e.val.2
  have ha : a ∈ blockLabels P := by simp [a, blockLabels, (P.prop e.val.1).2]
  have hb : b ∈ blockLabels P := by simp [b, blockLabels, (P.prop e.val.2).2]
  change 1 - ((if a = b then 1 else 0 : ℕ) : ℝ) = _
  by_cases hab : a = b
  · have hz (i : Fin n) : separates (block P i) e = 0 := by
      have he : P.val e.val.1 = P.val e.val.2 := hab
      simp [separates, block, he]
    simp [hab, hz]
  · have hi (i : Fin n) : separates (block P i) e =
        (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
      have hh (j : Fin n) : j ∈ block P i ↔ P.val j = i := by simp [block]
      simp only [separates, hh]
      change (if (a = i ↔ b = i) then 0 else 1) = _
      by_cases hia : i = a <;> by_cases hib : i = b <;> simp_all [eq_comm]
    simp_rw [hi]
    norm_num [hab, Finset.sum_add_distrib, ha, hb]

/-- Adjacent attainable counts bound every threshold score with the specified common marginal. -/
theorem equal_marginal_threshold_bounds {n a b : ℕ} {t : ℤ}
    (ht : 1 ≤ t ∧ t ≤ (pairTotal n : ℤ))
    (hcounts : AdjacentCounts n t a b)
    (p : ℝ) (q : Law (Partition n)) (hq : Compatible (fun _ : Edge n => p) q) :
    max 0 (((pairTotal n : ℝ) * p - a) / ((pairTotal n : ℝ) - a)) ≤ expectation q (threshold t) ∧
      expectation q (threshold t) ≤ min 1 ((pairTotal n : ℝ) * p / b) := by
  have haNat : a < pairTotal n := by exact_mod_cast hcounts.2.2.1.trans_le ht.2
  have hbNat : 0 < b := by
    exact_mod_cast (show (0 : ℤ) < (b : ℤ) from lt_of_lt_of_le (by omega) hcounts.2.2.2.1)
  have ha : (a : ℝ) < pairTotal n := by exact_mod_cast haNat
  have hb : 0 < (b : ℝ) := by exact_mod_cast hbNat
  let m : ℝ := pairTotal n
  let μ := m * p
  let Q := expectation q (threshold t)
  have mean : expectation q (fun P => count P) = μ := by
    rw [pair_count_expectation _ q hq]
    simp [μ, m, edge_card, nsmul_eq_mul]
  have hQ₀ : 0 ≤ Q := by
    apply Finset.sum_nonneg
    intro P _
    apply mul_nonneg (q.nonneg P)
    simp only [threshold]
    split_ifs <;> norm_num
  have hQ₁ : Q ≤ 1 := by
    rw [← q.total]
    apply Finset.sum_le_sum
    intro P _
    simp only [threshold]
    split_ifs <;> simp [q.nonneg P]
  have low : b * Q ≤ μ := by
    rw [← mean]
    simp only [Q, expectation, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro P _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (q.nonneg P)
    by_cases hP : t ≤ (count P : ℤ)
    · simp only [threshold, ite_eq_left hP, mul_one]
      exact_mod_cast hcounts.2.2.2.2.2 (count P) ⟨P, rfl⟩ hP
    · simp [threshold, hP]
  have high : μ ≤ a + (m - a) * Q := by
    rw [← mean]
    calc
      _ ≤ ∑ P, q.weight P * ((a : ℝ) + (m - a) * threshold t P) := by
        apply Finset.sum_le_sum
        intro P _
        apply mul_le_mul_of_nonneg_left _ (q.nonneg P)
        by_cases hP : t ≤ (count P : ℤ)
        · simpa [m, threshold, hP] using (show (count P : ℝ) ≤ pairTotal n by exact_mod_cast count_le_total P)
        · simp only [threshold, ite_eq_right hP, mul_zero, add_zero]
          exact_mod_cast hcounts.2.2.2.2.1 (count P) ⟨P, rfl⟩ (lt_of_not_ge hP)
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, q.total, one_mul, Q, expectation]
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro P _
        ring
  change max 0 ((μ - a) / (m - a)) ≤ Q ∧ Q ≤ min 1 (μ / b)
  refine ⟨max_le hQ₀ ((div_le_iff₀ (sub_pos.mpr ha)).2 ?_), le_min hQ₁ ((le_div_iff₀ hb).2 ?_)⟩
  · linarith
  · linarith

end ColumnReliability
