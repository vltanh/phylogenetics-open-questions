import LilyLongBranch.Scores

namespace LilyLongBranch

noncomputable section

theorem empirical_denominators {d : Fin 6 → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hord : Monotone d) :
    asymDenominator d ≤ 2 * symDenominator d ∧
      printedAsymDenominator d ≤ 2 * symDenominator d ∧
      asymDenominator d ≤ printedAsymDenominator d := by
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
  have h3 := hd 3; have h4 := hd 4; have h5 := hd 5
  have h23 := hord (show (2 : Fin 6) ≤ 3 by decide)
  have h24 := hord (show (2 : Fin 6) ≤ 4 by decide)
  have h25 := hord (show (2 : Fin 6) ≤ 5 by decide)
  unfold asymDenominator symDenominator printedAsymDenominator
  constructor
  · linarith
  constructor <;> linarith

private lemma inverse_comparison {Ds Da : ℝ}
    (hDs : 0 < Ds) (hDa : 0 < Da) (hD : Da ≤ 2 * Ds) :
    0 < 3 / Da ∧ max (3 / Ds) (3 / Da) / 2 ≤ 3 / Da := by
  have ha : 0 < 3 / Da := by positivity
  have h : 3 / (2 * Ds) ≤ 3 / Da :=
    div_le_div_of_nonneg_left (by norm_num) hDa hD
  have he : 3 / (2 * Ds) = (3 / Ds) / 2 := by ring
  rw [he] at h
  refine ⟨ha, ?_⟩
  have hm : max (3 / Ds) (3 / Da) ≤ 2 * (3 / Da) :=
    max_le (by linarith) (by linarith)
  linarith

theorem empirical_beta_comparison {d : Fin 6 → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hord : Monotone d)
    (hDs : 0 < symDenominator d) (hDa : 0 < asymDenominator d) :
    (0 < betaAsym d ∧ max (betaSym d) (betaAsym d) / 2 ≤ betaAsym d) ∧
    (0 < betaAsymPrinted d ∧ max (betaSym d) (betaAsymPrinted d) / 2 ≤ betaAsymPrinted d) := by
  obtain ⟨ha,hp,hap⟩ := empirical_denominators hd hord
  exact ⟨inverse_comparison hDs hDa ha,
    inverse_comparison hDs (lt_of_lt_of_le hDa hap) hp⟩

theorem empirical_denominator_lower {d : Fin 6 → ℝ} {v : ℝ}
    (hd : ∀ i, 0 ≤ d i)
    (hv : ∀ i : Fin 6, 1 ≤ i → v ≤ d i) :
    3 * v ≤ symDenominator d ∧ 3 * v ≤ asymDenominator d ∧
      3 * v ≤ printedAsymDenominator d := by
  have h0 := hd 0; have h2 := hd 2
  have h1 := hv 1 (by decide); have h2' := hv 2 (by decide)
  have h3 := hv 3 (by decide); have h4 := hv 4 (by decide)
  have h5 := hv 5 (by decide)
  unfold symDenominator asymDenominator printedAsymDenominator
  constructor
  · linarith
  constructor <;> linarith

private lemma beta_upper {D ν R : ℝ} (hν : 0 < ν) (hR : 0 < R)
    (hD : 3 * (R / (2 * ν)) ≤ D) : 3 / D ≤ 2 * ν / R := by
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hmul : 3 * R ≤ 2 * ν * D := by
    have h := mul_le_mul_of_nonneg_left hD (show 0 ≤ 2 * ν by positivity)
    have he : (2 * ν) * (3 * (R / (2 * ν))) = 3 * R := by
      field_simp [ne_of_gt hν]
      <;> ring
    rwa [he] at h
  apply (div_le_iff₀ hDpos).2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hR).mpr
  nlinarith

theorem empirical_beta_upper {d : Fin 6 → ℝ} {ν R : ℝ}
    (hν : 0 < ν) (hR : 0 < R) (hd : ∀ i, 0 ≤ d i)
    (hfast : ∀ i : Fin 6, 1 ≤ i → R / (2 * ν) ≤ d i) :
    max (betaSym d) (betaAsym d) ≤ 2 * ν / R ∧
      max (betaSym d) (betaAsymPrinted d) ≤ 2 * ν / R := by
  obtain ⟨hs,ha,hp⟩ := empirical_denominator_lower hd hfast
  exact ⟨max_le (beta_upper hν hR hs) (beta_upper hν hR ha),
    max_le (beta_upper hν hR hs) (beta_upper hν hR hp)⟩

theorem exp_negative_threshold {R κ : ℝ} (hκ : 0 < κ)
    (hR : Real.log (8 / κ) ≤ R) : Real.exp (-R) ≤ κ / 8 := by
  have he : 8 / κ ≤ Real.exp R := by
    have h := Real.exp_le_exp.mpr hR
    simpa [Real.exp_log (show 0 < 8 / κ by positivity)] using h
  rw [Real.exp_neg, inv_eq_one_div]
  apply (div_le_iff₀ (Real.exp_pos R)).2
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ κ / 8 by positivity)
  have hc : (κ / 8) * (8 / κ) = 1 := by field_simp [ne_of_gt hκ]
  rw [hc] at h
  exact h

/-- A fully explicit, conservative terminal-length threshold. Its role is to
certify a nonempty open failure region; direct score tests are much sharper. -/
theorem terminal_threshold {rate ν κ R b : ℝ}
    (hrate : 0 < rate) (hν : 0 < ν) (hκ : 0 < κ)
    (hR64 : 64 ≤ R)
    (hRlarge : 8192 ≤ 3 * retention rate ν * κ * R)
    (hb0 : 0 ≤ b) (hb : b ≤ 2 * ν / R) :
    b / ν ≤ 1 / 32 ∧ (512 / ν ^ 2) * b ≤ 3 * coefficientScale rate ν * κ / 16 := by
  have hR : 0 < R := by linarith
  have hν0 : ν ≠ 0 := ne_of_gt hν
  have hbR : b * R ≤ 2 * ν := (le_div_iff₀ hR).1 hb
  obtain ⟨hκ0,hκ1⟩ := retention_bounds hrate hν
  constructor
  · apply (div_le_iff₀ hν).2
    nlinarith [mul_le_mul_of_nonneg_left hR64 hb0]
  · have hmain : 8192 * b ≤ 6 * retention rate ν * κ * ν := by
      have h1 := mul_le_mul_of_nonneg_left hRlarge hb0
      have h2 := mul_le_mul_of_nonneg_left hbR
        (show 0 ≤ 3 * retention rate ν * κ by positivity)
      nlinarith
    have hl : (512 / ν ^ 2) * b = (512 * b) / ν ^ 2 := by ring
    have hr : 3 * coefficientScale rate ν * κ / 16 =
        (6 * retention rate ν * κ * ν / 16) / ν ^ 2 := by
      unfold coefficientScale
      field_simp [hν0]
      <;> ring
    rw [hl, hr]
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < ν ^ 2)).2
    nlinarith

end
end LilyLongBranch
