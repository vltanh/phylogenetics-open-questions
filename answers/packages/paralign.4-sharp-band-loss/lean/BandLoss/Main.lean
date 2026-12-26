import BandLoss.Witness

namespace BandLoss

/-- Exact unrestricted affine local-alignment optimum, for every block count. -/
theorem exact_full {R k : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) :
    IsGreatest (Scores R k) (bestFull R k) := by
  exact ⟨full_attains hR hk, fun _ hs => score_full_upper hR hk hs⟩

/-- Exact optimum even when the diagonal band's translation is chosen optimally. -/
theorem exact_band {R k w : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) :
    IsGreatest (BandScores R k w) (bestBand R k w) := by
  exact ⟨band_attains hR hk, fun _ hs => score_band_upper hR hk hs⟩

/-- The full optimum is recovered precisely when the band's diagonal span is at least k-1. -/
theorem exact_recovery_iff {R k w : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) :
    bestBand R k w = bestFull R k ↔ k - 1 ≤ w := by
  unfold bestBand bestFull
  by_cases h : k - 1 ≤ w
  · rw [min_eq_right h]
    omega
  · rw [min_eq_left (by omega : w ≤ k - 1)]
    omega

/-- Exact inversion for every attainable integer target, including targets below zero. -/
theorem target_iff {R k w : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) (T : ℤ)
    (hT : T ≤ bestFull R k) :
    (∃ s ∈ BandScores R k w, T ≤ s) ↔ T ≤ (R : ℤ) + (w : ℤ) := by
  constructor
  · rintro ⟨s, ⟨lo, a, b, hm, hw⟩, hTs⟩
    have hu := score_strip_upper hR hw
    omega
  · intro hTw
    refine ⟨bestBand R k w, band_attains hR hk, ?_⟩
    unfold bestBand bestFull at *
    by_cases h : w ≤ k - 1
    · rw [min_eq_left h]
      exact hTw
    · rw [min_eq_right (by omega : k - 1 ≤ w)]
      omega

/-- For a natural target T not exceeding the full optimum, the least span is T-R
with natural subtraction. This is a constructive minimum, not just a bound. -/
theorem minimum_span {R k T : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k)
    (hT : (T : ℤ) ≤ bestFull R k) :
    IsLeast {w : ℕ | ∃ s ∈ BandScores R k w, (T : ℤ) ≤ s} (T - R) := by
  constructor
  · exact (target_iff (w := T - R) hR hk T hT).2 (by omega)
  · intro w hw
    have h := (target_iff (w := w) hR hk T hT).1 hw
    omega

/-- Exact rational retained-score criterion; widths count diagonal span. -/
theorem retained_fraction_iff {R k w : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k)
    (α : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α * (bestFull R k : ℚ) ≤ (bestBand R k w : ℚ) ↔
      α * (bestFull R k : ℚ) ≤ (R : ℚ) + (w : ℚ) := by
  by_cases h : w ≤ k - 1
  · simp [bestBand, min_eq_left h]
  · have hw : k - 1 ≤ w := by omega
    have hf : bestBand R k w = bestFull R k := (exact_recovery_iff hR hk).2 hw
    have hp : (0 : ℚ) ≤ (bestFull R k : ℚ) := by
      have hi : (0 : ℤ) ≤ bestFull R k := by unfold bestFull; omega
      exact_mod_cast hi
    have ha : α * (bestFull R k : ℚ) ≤ (bestFull R k : ℚ) := by nlinarith
    have hb : (bestFull R k : ℚ) ≤ (R : ℚ) + (w : ℚ) := by
      have hi : bestFull R k ≤ (R : ℤ) + (w : ℤ) := by unfold bestFull; omega
      exact_mod_cast hi
    rw [hf]
    exact iff_of_true ha (ha.trans hb)

/-- A finite reciprocal-factor obstruction, avoiding any unformalized asymptotics. -/
theorem reciprocal_loss (R w N : ℕ) (hR : 2 ≤ R) (hN : 1 ≤ N) :
    let k := N * (w + R) + 1
    (N : ℤ) * bestBand R k w < bestFull R k := by
  dsimp
  have hu : bestBand R (N * (w + R) + 1) w ≤ (R : ℤ) + (w : ℤ) := by
    unfold bestBand
    have hh := min_le_left w (N * (w + R) + 1 - 1)
    omega
  have hn : 0 ≤ (N : ℤ) := by omega
  have hm := mul_le_mul_of_nonneg_left hu hn
  unfold bestFull
  push_cast at *
  nlinarith

end BandLoss
