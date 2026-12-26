module

public import GDLPooled.ModelDefs

public import GDLPooled.Identification
public import GDLPooled.RateParameters
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace GDLPooled

open scoped ENNReal

noncomputable section

theorem hasSum_shifted_geometric_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * q ^ n) (1 / (1 - q) ^ 2) := by
  have hn : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have hq : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  convert (hasSum_coe_mul_geometric_of_norm_lt_one hn).add
    (hasSum_geometric_of_norm_lt_one hn) using 1
  · funext n
    ring1
  · field_simp
    ring1

theorem hasSum_shifted_geometric_two {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * q ^ n) ((1 + q) / (1 - q) ^ 3) := by
  have hn : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have hq : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  convert (hasSum_sq_mul_geometric_of_norm_lt_one hn).add
    (((hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left 2).add
      (hasSum_geometric_of_norm_lt_one hn)) using 1
  · funext n
    ring1
  · field_simp
    ring1

theorem geometricWeight_normalized {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' n, geometricWeight p q n = 1 := by
  have hn : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have hq : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  have hs : HasSum (fun n : ℕ => (1 - p) * (1 - q) * q ^ n) (1 - p) := by
    convert (hasSum_geometric_of_norm_lt_one hn).mul_left ((1 - p) * (1 - q)) using 1
    field_simp
  have hnneg (n : ℕ) : 0 ≤ (1 - p) * (1 - q) * q ^ n := by positivity
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [geometricWeight]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnneg hs.summable, hs.tsum_eq,
    ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
  simp

theorem exists_geometricLaw {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ law : DiscreteLaw ℕ, IsGeometric law p q :=
  ⟨⟨geometricWeight p q, geometricWeight_normalized hp0 hp1 hq0 hq1⟩, fun _ => rfl⟩

theorem geometric_moment_one {law : DiscreteLaw ℕ} {p q : ℝ}
    (hlaw : IsGeometric law p q)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    countMoment law 1 = ENNReal.ofReal ((1 - p) / (1 - q)) := by
  have hq : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  have hs : HasSum
      (fun n : ℕ => ((1 - p) * (1 - q) * q ^ n) * ((n : ℝ) + 1))
      ((1 - p) / (1 - q)) := by
    convert (hasSum_shifted_geometric_one hq0 hq1).mul_left ((1 - p) * (1 - q)) using 1
    · funext n
      ring1
    · field_simp
  have hnneg (n : ℕ) : 0 ≤ ((1 - p) * (1 - q) * q ^ n) * ((n : ℝ) + 1) := by positivity
  dsimp [IsGeometric] at hlaw
  unfold countMoment DiscreteLaw.expect
  simp only [hlaw, pow_one]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [geometricWeight, Nat.cast_zero, mul_zero, zero_add, Nat.cast_add, Nat.cast_one]
  have he (n : ℕ) : ENNReal.ofReal ((1 - p) * (1 - q) * q ^ n) * ((n : ℝ≥0∞) + 1) =
      ENNReal.ofReal (((1 - p) * (1 - q) * q ^ n) * ((n : ℝ) + 1)) := by
    rw [ENNReal.ofReal_mul (p := (1 - p) * (1 - q) * q ^ n) (q := (n : ℝ) + 1)
      (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  simp only [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnneg hs.summable, hs.tsum_eq]

theorem geometric_moment_two {law : DiscreteLaw ℕ} {p q : ℝ}
    (hlaw : IsGeometric law p q)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    countMoment law 2 = ENNReal.ofReal ((1 - p) * (1 + q) / (1 - q) ^ 2) := by
  have hq : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  have hs : HasSum
      (fun n : ℕ => ((1 - p) * (1 - q) * q ^ n) * ((n : ℝ) + 1) ^ 2)
      ((1 - p) * (1 + q) / (1 - q) ^ 2) := by
    convert (hasSum_shifted_geometric_two hq0 hq1).mul_left ((1 - p) * (1 - q)) using 1
    · funext n
      ring1
    · field_simp
  have hnneg (n : ℕ) : 0 ≤ ((1 - p) * (1 - q) * q ^ n) * ((n : ℝ) + 1) ^ 2 := by positivity
  dsimp [IsGeometric] at hlaw
  unfold countMoment DiscreteLaw.expect
  simp only [hlaw]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [geometricWeight, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
    zero_add, Nat.cast_add, Nat.cast_one]
  have he (n : ℕ) : ENNReal.ofReal ((1 - p) * (1 - q) * q ^ n) * ((n : ℝ≥0∞) + 1) ^ 2 =
      ENNReal.ofReal (((1 - p) * (1 - q) * q ^ n) * ((n : ℝ) + 1) ^ 2) := by
    rw [ENNReal.ofReal_mul (p := (1 - p) * (1 - q) * q ^ n) (q := ((n : ℝ) + 1) ^ 2)
      (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  simp only [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnneg hs.summable, hs.tsum_eq]

theorem geometric_dispersion {law : DiscreteLaw ℕ} {p q : ℝ}
    (hlaw : IsGeometric law p q)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (countMoment law 2).toReal / (countMoment law 1).toReal ^ 2 - 1 = (p + q) / (1 - p) := by
  have hp : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  have hq : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  rw [geometric_moment_one hlaw hp0 hp1.le hq0 hq1,
    geometric_moment_two hlaw hp0 hp1.le hq0 hq1,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  field_simp
  ring1

theorem birth_death_count_dispersion {law : DiscreteLaw ℕ} {birth death t : ℝ}
    (hb : 0 ≤ birth) (hd : 0 ≤ death) (ht : 0 ≤ t)
    (hlaw : IsGeometric law (extinctionProb birth death t) (geometricRatio birth death t)) :
    (countMoment law 2).toReal / (countMoment law 1).toReal ^ 2 - 1 =
      branchDispersion birth death t := by
  obtain ⟨hp0, hp1, hq0, hq1⟩ := count_parameters_valid hb hd ht
  rw [geometric_dispersion hlaw hp0 hp1 hq0 hq1]
  exact birth_death_dispersion_parameters hb hd ht

end

end GDLPooled
