import PairwiseInformation.Defs

namespace PairwiseInformation

theorem sameSummary_iff (x y : Counts) : SameSummary x y ↔
    ∃ k : ℤ, (y.same : ℤ) = x.same + k ∧
      (y.one : ℤ) = x.one - k ∧ (y.two : ℤ) = x.two - k ∧
      (y.three : ℤ) = x.three - k ∧ (y.distinct : ℤ) = x.distinct + 2*k := by
  unfold SameSummary Counts.total Counts.d12 Counts.d13 Counts.d23
  constructor
  · rintro ⟨ht, h12, h13, h23⟩
    refine ⟨(y.same : ℤ) - x.same, ?_⟩
    omega
  · rintro ⟨k, h0, h1, h2, h3, h4⟩
    omega

theorem recover_with_one_count {x y : Counts} (h : SameSummary x y)
    (h0 : x.same = y.same) : x = y := by
  obtain ⟨k, hk⟩ := (sameSummary_iff x y).mp h
  ext <;> omega

theorem small_sample_injective {x y : Counts} (h : SameSummary x y)
    (hn : x.total < 3) : x = y := by
  obtain ⟨k, h0, h1, h2, h3, h4⟩ := (sameSummary_iff x y).mp h
  have ht := h.1
  unfold Counts.total at hn ht
  have hk : k = 0 := by omega
  ext <;> omega

theorem binary_counts_injective {x y : Counts} (h : SameSummary x y)
    (hx : x.distinct = 0) (hy : y.distinct = 0) : x = y := by
  obtain ⟨k, h0, h1, h2, h3, h4⟩ := (sameSummary_iff x y).mp h
  ext <;> omega

theorem score_difference {x y : Counts} (h : SameSummary x y) (l : LogProfile) :
    score l y - score l x = ((y.same : ℝ) - x.same) * contrast l := by
  have ht : (x.same : ℝ) + x.one + x.two + x.three + x.distinct =
      y.same + y.one + y.two + y.three + y.distinct := by
    exact_mod_cast h.1
  have h12 : (x.one : ℝ) + x.two + x.distinct = y.one + y.two + y.distinct := by
    exact_mod_cast h.2.1
  have h13 : (x.one : ℝ) + x.three + x.distinct = y.one + y.three + y.distinct := by
    exact_mod_cast h.2.2.1
  have h23 : (x.two : ℝ) + x.three + x.distinct = y.two + y.three + y.distinct := by
    exact_mod_cast h.2.2.2
  have h1 : (y.one : ℝ) = x.one - ((y.same : ℝ) - x.same) := by linarith
  have h2 : (y.two : ℝ) = x.two - ((y.same : ℝ) - x.same) := by linarith
  have h3 : (y.three : ℝ) = x.three - ((y.same : ℝ) - x.same) := by linarith
  have h4 : (y.distinct : ℝ) = x.distinct + 2*((y.same : ℝ) - x.same) := by linarith
  unfold score contrast
  rw [h1, h2, h3, h4]
  ring

theorem log_contrast_eq_log_odds (p : Fin 5 → ℝ) (hp : ∀ i, 0 < p i) :
    contrast (logProfile p) = Real.log (odds p) := by
  unfold contrast logProfile odds
  dsimp
  have h0 : p 0 ≠ 0 := ne_of_gt (hp 0)
  have h1 : p 1 ≠ 0 := ne_of_gt (hp 1)
  have h2 : p 2 ≠ 0 := ne_of_gt (hp 2)
  have h3 : p 3 ≠ 0 := ne_of_gt (hp 3)
  have h4 : p 4 ≠ 0 := ne_of_gt (hp 4)
  rw [Real.log_div (mul_ne_zero h0 (pow_ne_zero 2 h4))
      (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Real.log_mul h0 (pow_ne_zero 2 h4), Real.log_pow,
    Real.log_mul (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2]
  ring

theorem shift_components (c : Counts) (k : ℤ)
    (hk : -(lowerSlack c : ℤ) ≤ k ∧ k ≤ upperSlack c) :
    ((shift c k).same : ℤ) = c.same + k ∧
      ((shift c k).one : ℤ) = c.one - k ∧
      ((shift c k).two : ℤ) = c.two - k ∧
      ((shift c k).three : ℤ) = c.three - k ∧
      ((shift c k).distinct : ℤ) = c.distinct + 2*k := by
  unfold lowerSlack upperSlack at hk
  have h0 : 0 ≤ (c.same : ℤ) + k := by omega
  have h1 : 0 ≤ (c.one : ℤ) - k := by omega
  have h2 : 0 ≤ (c.two : ℤ) - k := by omega
  have h3 : 0 ≤ (c.three : ℤ) - k := by omega
  have h4 : 0 ≤ (c.distinct : ℤ) + 2*k := by omega
  simp only [shift, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1,
    Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h3, Int.toNat_of_nonneg h4,
    and_self]

theorem mem_fibre (x y : Counts) : y ∈ fibre x ↔ SameSummary x y := by
  rw [fibre, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact (sameSummary_iff x (shift x k)).mpr ⟨k, shift_components x k (by simpa using hk)⟩
  · intro h
    obtain ⟨k, h0, h1, h2, h3, h4⟩ := (sameSummary_iff x y).mp h
    have hk : -(lowerSlack x : ℤ) ≤ k ∧ k ≤ upperSlack x := by
      unfold lowerSlack upperSlack
      omega
    refine ⟨k, (Finset.mem_Icc.mpr hk), ?_⟩
    have hs := shift_components x k hk
    ext <;> omega

theorem fibre_card (x : Counts) :
    (fibre x).card = upperSlack x + lowerSlack x + 1 := by
  unfold fibre
  rw [Finset.card_image_of_injOn]
  · rw [Int.card_Icc]
    omega
  · intro k hk j hj he
    have hk' := (shift_components x k (Finset.mem_Icc.mp hk)).1
    have hj' := (shift_components x j (Finset.mem_Icc.mp hj)).1
    have hh := congrArg Counts.same he
    omega

theorem fibre_card_le (x : Counts) : (fibre x).card ≤ x.total / 3 + 1 := by
  rw [fibre_card]
  unfold lowerSlack upperSlack Counts.total
  omega

theorem fibre_card_sharp (n : ℕ) :
    ∃ x : Counts, x.total = n ∧ (fibre x).card = n / 3 + 1 := by
  refine ⟨⟨n%3, n/3, n/3, n/3, 0⟩, ?_, ?_⟩
  · dsimp [Counts.total]
    omega
  · rw [fibre_card]
    simp [upperSlack, lowerSlack]

end PairwiseInformation
