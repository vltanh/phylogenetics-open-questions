module

public import VoteWeights.Basic

public noncomputable section

namespace VoteWeights

open Finset Filter
open scoped Topology

theorem crossPotential_real {m r : ℕ} (f : Fin m → Option (Fin r)) :
    (crossPotential f : ℝ) =
      (m : ℝ)^2 - (m - ((univ.filter fun v => f v = none).card : ℝ))^2 := by
  let h := (univ.filter fun v => f v = none).card
  let t := (univ.filter fun v => (f v).isSome = true).card
  have ht : h + t = m := by
    simpa [h, t, Option.isSome_iff_ne_none] using
      card_filter_add_card_filter_not (s := univ) (fun v => f v = none)
  have htm : t ≤ m := by omega
  have hcast : (t : ℝ) = m - (h : ℝ) := by
    rw [eq_sub_iff_add_eq, add_comm, ← Nat.cast_add, ht]
  rw [cross_mask_count, Nat.cast_sub (Nat.pow_le_pow_left htm 2), Nat.cast_pow,
    Nat.cast_pow, hcast]

/-- Bounded rounding of the abstainer count changes the cross-edge mean
by at most a constant times the ratio of log block size to block size. -/
theorem cross_mean_error {m r : ℕ} (f : Fin m → Option (Fin r)) (ρ b C : ℝ)
    (hm : 1 ≤ m) (abstain : ρ ∈ Set.Ioo 0 1)
    (rounding : |((univ.filter fun v => f v = none).card : ℝ) - ρ * m| ≤ C) :
    |(crossPotential f : ℝ) * (b * Real.log m / (m : ℝ)^2) -
      b * (2 * ρ - ρ ^ 2) * Real.log m| ≤ 2 * C * |b| * (Real.log m / m) := by
  let h : ℝ := (univ.filter fun v => f v = none).card
  have hm1 : 1 ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1
  have h0 : 0 ≤ h := Nat.cast_nonneg _
  have hm' : h ≤ m := Nat.cast_le.mpr (by
    simpa using card_filter_le univ (fun v => f v = none))
  have hρ : 0 ≤ ρ * (m : ℝ) := mul_nonneg abstain.1.le hm0.le
  have hρ' : ρ * (m : ℝ) ≤ m := mul_le_of_le_one_left hm0.le abstain.2.le
  have hsum : |2 * (m : ℝ) - h - ρ * m| ≤ 2 * m := by
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * (m : ℝ) - h - ρ * m)]
    linarith
  rw [crossPotential_real]
  calc
    _ = |(h - ρ * m) * (2 * m - h - ρ * m) * (b * Real.log m / (m : ℝ)^2)| := by
      congr 1
      unfold h
      field_simp
      ring
    _ ≤ C * (2 * m) * (|b| * Real.log m / (m : ℝ)^2) := by
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_nonneg (Real.log_nonneg hm1),
        abs_of_nonneg (sq_nonneg (m : ℝ))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul rounding hsum (abs_nonneg _) ((abs_nonneg _).trans rounding))
        (div_nonneg (mul_nonneg (abs_nonneg _) (Real.log_nonneg hm1)) (sq_nonneg _))
    _ = _ := by field_simp

theorem cross_mean_tendsto {r : ℕ} (f : (m : ℕ) → Fin m → Option (Fin r)) (ρ b : ℝ)
    (abstain : ρ ∈ Set.Ioo 0 1)
    (rounding : ∃ C : ℝ, ∀ᶠ m in atTop,
      |((univ.filter fun v => f m v = none).card : ℝ) - ρ * m| ≤ C) :
    Tendsto (fun m => (crossPotential (f m) : ℝ) * (b * Real.log m / (m : ℝ)^2) -
      b * (2 * ρ - ρ ^ 2) * Real.log m) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := rounding
  have hl : Tendsto (fun m : ℕ => Real.log m / (m : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hb := hl.const_mul (2 * C * |b|)
  rw [mul_zero] at hb
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ hb
  filter_upwards [eventually_ge_atTop 1, hC] with m hm h
  exact cross_mean_error (f m) ρ b C hm abstain h

theorem cross_mean {r : ℕ} (f : (m : ℕ) → Fin m → Option (Fin r)) (ρ b : ℝ)
    (abstain : ρ ∈ Set.Ioo 0 1)
    (rounding : ∃ C : ℝ, ∀ᶠ m in atTop,
      |((univ.filter fun v => f m v = none).card : ℝ) - ρ * m| ≤ C) :
    ∃ C : ℝ, ∀ᶠ m in atTop, |(crossPotential (f m) : ℝ) * (b * Real.log m / (m : ℝ)^2) -
      b * (2 * ρ - ρ ^ 2) * Real.log m| ≤ C := by
  have ht := (cross_mean_tendsto f ρ b abstain rounding).abs
  rw [abs_zero] at ht
  exact ⟨1, ht.eventually_le_const zero_lt_one⟩

end VoteWeights
