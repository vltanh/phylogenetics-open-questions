import PIPLength.Defs

/-!
Finite JC pruning and positive continuous-time realizations of the examples.
The Poisson thinning likelihood is the published PIP formula; the finite
column computations and all parameter realizations below are proved here.
-/

namespace PIPLength

noncomputable section

theorem jc_sum (z : ℝ) (a : Fin 4) : ∑ b : Fin 4, jc z a b = 1 := by
  fin_cases a <;> norm_num [jc, Fin.sum_univ_succ] <;> ring

theorem jc_nonnegative (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (a b : Fin 4) : 0 ≤ jc z a b := by
  unfold jc
  split_ifs <;> linarith

theorem jc_convolution (z₁ z₂ : ℝ) (a b : Fin 4) :
    (∑ r : Fin 4, (1 / 4 : ℝ) * jc z₁ r a * jc z₂ r b) =
      (1 / 4 : ℝ) * jc (z₁ * z₂) a b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [jc, Fin.sum_univ_succ] <;> ring

theorem root_pair_closed (ρ u v z₁ z₂ : ℝ) (a b : Fin 4) :
    rootPairIntensity ρ u v z₁ z₂ a b =
      if a = b then matchIntensity ρ (u * v) (z₁ * z₂)
      else mismatchIntensity ρ (u * v) (z₁ * z₂) := by
  rw [rootPairIntensity, jc_convolution]
  unfold jc matchIntensity mismatchIntensity
  split_ifs <;> ring

theorem singleton_closed (ρ u v : ℝ) :
    singletonIntensity ρ u v = gapIntensity ρ (u * v) := by
  unfold singletonIntensity gapIntensity
  ring

theorem singleton_symmetric (ρ u v : ℝ) :
    singletonIntensity ρ u v = singletonIntensity ρ v u := by
  rw [singleton_closed, singleton_closed, mul_comm u v]

theorem visible_intensity (ρ d z : ℝ) :
    4 * matchIntensity ρ d z + 12 * mismatchIntensity ρ d z +
      8 * gapIntensity ρ d = ρ * (2 - d) := by
  unfold matchIntensity mismatchIntensity gapIntensity
  ring

theorem canonical_parameters (R : ℝ) (hR : 1 < R) :
    0 < familyRho R ∧ 0 < familyZ R ∧ familyZ R < 1 ∧ 0 < familyG R := by
  have hden : 0 < R + 3 := by linarith
  refine ⟨div_pos (by norm_num) hden, div_pos (by linarith) hden, ?_,
    div_pos (by norm_num) hden⟩
  change (R - 1) / (R + 3) < 1
  apply (div_lt_iff₀ hden).2
  linarith

theorem canonical_intensities (R : ℝ) (hR : R + 3 ≠ 0) :
    gapIntensity (familyRho R) (1 / 2) = familyG R ∧
    mismatchIntensity (familyRho R) (1 / 2) (familyZ R) = (familyG R) ^ 2 ∧
    matchIntensity (familyRho R) (1 / 2) (familyZ R) = R * (familyG R) ^ 2 := by
  unfold gapIntensity mismatchIntensity matchIntensity familyRho familyZ familyG
  constructor
  · field_simp [hR]
    <;> ring
  constructor <;> field_simp [hR] <;> ring

/-- Every interior survival/JC attenuation pair comes from two equal,
strictly positive branches, deletion rate one and a strictly positive JC
decay rate. The JC off-diagonal substitution rate is one quarter of `s`. -/
theorem positive_rate_realization (d z : ℝ)
    (hd₀ : 0 < d) (hd₁ : d < 1) (hz₀ : 0 < z) (hz₁ : z < 1) :
    ∃ t s : ℝ, 0 < t ∧ 0 < s ∧
      Real.exp (-t) * Real.exp (-t) = d ∧
      Real.exp (-(s * t)) * Real.exp (-(s * t)) = z := by
  have hld : Real.log d < 0 := Real.log_neg hd₀ hd₁
  have hlz : Real.log z < 0 := Real.log_neg hz₀ hz₁
  have hldne : Real.log d ≠ 0 := ne_of_lt hld
  refine ⟨-(Real.log d) / 2, Real.log z / Real.log d, ?_, ?_, ?_, ?_⟩
  · exact div_pos (neg_pos.mpr hld) (by norm_num)
  · exact div_pos_of_neg_of_neg hlz hld
  · rw [← Real.exp_add]
    have he : -(-(Real.log d) / 2) + -(-(Real.log d) / 2) = Real.log d := by ring
    rw [he, Real.exp_log hd₀]
  · rw [← Real.exp_add]
    have he : -(Real.log z / Real.log d * (-(Real.log d) / 2)) +
        -(Real.log z / Real.log d * (-(Real.log d) / 2)) = Real.log z := by
      field_simp [hldne]
      <;> ring
    rw [he, Real.exp_log hz₀]

/-- The entire contrast family, not only a numerical instance, is realized
by positive finite continuous-time parameters. -/
theorem canonical_positive_model (R : ℝ) (hR : 1 < R) :
    0 < familyRho R ∧ 0 < familyG R ∧
    ∃ t s : ℝ, 0 < t ∧ 0 < s ∧
      Real.exp (-t) * Real.exp (-t) = (1 / 2 : ℝ) ∧
      Real.exp (-(s * t)) * Real.exp (-(s * t)) = familyZ R := by
  obtain ⟨hr, hz₀, hz₁, hg⟩ := canonical_parameters R hR
  exact ⟨hr, hg, positive_rate_realization (1 / 2) (familyZ R)
    (by norm_num) (by norm_num) hz₀ hz₁⟩

/-- One may prescribe the stationary expected sequence length `ρ` in
advance, including setting it equal to the observed sequence length. -/
theorem prescribed_ratio_parameters (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hprod : ρ < r * (r + 1)) :
    0 < r / (r + 1) ∧ r / (r + 1) < 1 ∧
    0 < 1 - ρ / (r * (r + 1)) ∧ 1 - ρ / (r * (r + 1)) < 1 ∧
    1 < 4 * r * (r + 1) / ρ - 3 ∧ 0 < ρ / (4 * (r + 1)) := by
  have hr₁ : 0 < r + 1 := by linarith
  have hp : 0 < r * (r + 1) := mul_pos hr hr₁
  have hsmall : ρ / (r * (r + 1)) < 1 := (div_lt_iff₀ hp).2 (by linarith)
  have hpos : 0 < ρ / (r * (r + 1)) := div_pos hρ hp
  refine ⟨div_pos hr hr₁, ?_, by linarith, by linarith, ?_, ?_⟩
  · apply (div_lt_iff₀ hr₁).2
    linarith
  · have hlarge : 4 < 4 * r * (r + 1) / ρ :=
      (lt_div_iff₀ hρ).2 (by nlinarith)
    linarith
  · positivity

theorem prescribed_ratio_intensities (ρ r : ℝ)
    (hρ : ρ ≠ 0) (hr : r ≠ 0) (hr₁ : r + 1 ≠ 0) :
    gapIntensity ρ (r / (r + 1)) = ρ / (4 * (r + 1)) ∧
    mismatchIntensity ρ (r / (r + 1)) (1 - ρ / (r * (r + 1))) =
      (ρ / (4 * (r + 1))) ^ 2 ∧
    matchIntensity ρ (r / (r + 1)) (1 - ρ / (r * (r + 1))) =
      (4 * r * (r + 1) / ρ - 3) * (ρ / (4 * (r + 1))) ^ 2 := by
  unfold gapIntensity mismatchIntensity matchIntensity
  constructor
  · field_simp [hr₁]
    <;> ring
  constructor <;> field_simp [hρ, hr, hr₁] <;> ring

/-- At any prescribed positive insertion/deletion ratio, the contrast is
unbounded; no zero-rate or zero-length limit is used by any witness. -/
theorem prescribed_ratio_unbounded (ρ M : ℝ) (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ ρ < r * (r + 1) ∧
      M < 4 * r * (r + 1) / ρ - 3 := by
  let r : ℝ := ρ * (|M| + 4) + 1
  have habs : 0 ≤ |M| := abs_nonneg M
  have hM : M ≤ |M| := le_abs_self M
  have hterm : 0 < ρ * (|M| + 4) := mul_pos hρ (by linarith)
  have hr : 0 < r := by dsimp [r]; linarith
  have hs : 0 < r * r := mul_pos hr hr
  have hρabs : 0 ≤ ρ * |M| := mul_nonneg (le_of_lt hρ) habs
  have hρM : ρ * M ≤ ρ * |M| := mul_le_mul_of_nonneg_left hM (le_of_lt hρ)
  have heq : r = ρ * (|M| + 4) + 1 := rfl
  refine ⟨r, hr, ?_, ?_⟩
  · nlinarith
  · have h : M + 3 < 4 * r * (r + 1) / ρ :=
      (lt_div_iff₀ hρ).2 (by nlinarith)
    linarith

end
end PIPLength
