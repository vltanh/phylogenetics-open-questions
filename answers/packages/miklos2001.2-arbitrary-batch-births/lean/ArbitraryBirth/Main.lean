module

public import ArbitraryBirth.Defs

@[expose] public section

open scoped BigOperators
open ArbitraryBirth

namespace ArbitraryBirthChallenge

private theorem active_nonnegative (rates : Rates) (retained : Prefix) (j : ℕ) :
    0 ≤ active rates retained j := by
  cases retained with
  | none => exact rates.birth_nonneg j
  | some size => by_cases h : j < size <;> simp [active, h, rates.birth_nonneg]

private theorem active_le_birth (rates : Rates) (retained : Prefix) (j : ℕ) :
    active rates retained j ≤ rates.birth j := by
  cases retained with
  | none => exact le_rfl
  | some size => by_cases h : j < size <;> simp [active, h, rates.birth_nonneg]

theorem active_series_summable (rates : Rates) (retained : Prefix) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Summable (fun j : ℕ => ‖(active rates retained j : ℂ) * z ^ (j + 1)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) rates.birth_hasSum.summable
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (active_nonnegative rates retained j)]
  refine (mul_le_of_le_one_right (active_nonnegative rates retained j) ?_).trans
    (active_le_birth rates retained j)
  exact pow_le_one₀ (norm_nonneg _) hz

theorem birth_series_tail (rates : Rates) (J : ℕ) (z : ℂ) (rho : ℝ)
    (hz : ‖z‖ ≤ rho) (hhi : rho ≤ 1) :
    ‖birthSeries rates none z - birthSeries rates (some J) z‖ ≤ rates.total * rho ^ (J + 1) := by
  have hr : 0 ≤ rho := (norm_nonneg _).trans hz
  have hz1 := hz.trans hhi
  let term (retained : Prefix) (j : ℕ) := (active rates retained j : ℂ) * z ^ (j + 1)
  have hs (retained : Prefix) : Summable (term retained) :=
    (active_series_summable rates retained z hz1).of_norm
  have hbound (j : ℕ) : ‖term none j - term (some J) j‖ ≤ rates.birth j * rho ^ (J + 1) := by
    by_cases hj : j < J
    · simp [term, active, hj]
      exact mul_nonneg (rates.birth_nonneg j) (pow_nonneg hr _)
    · simp only [term, active, hj, ite_false, Complex.ofReal_zero, zero_mul, sub_zero, norm_mul,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rates.birth_nonneg j)]
      apply mul_le_mul_of_nonneg_left _ (rates.birth_nonneg j)
      exact (pow_le_pow_left₀ (norm_nonneg _) hz _).trans
        (pow_le_pow_of_le_one hr hhi (by omega))
  have hscale := rates.birth_hasSum.mul_right (rho ^ (J + 1))
  have hsum := Summable.of_nonneg_of_le (fun j => norm_nonneg (term none j - term (some J) j))
    hbound hscale.summable
  change ‖(∑' j, term none j) - ∑' j, term (some J) j‖ ≤ _
  rw [← (hs none).tsum_sub (hs (some J))]
  exact (norm_tsum_le_tsum_norm hsum).trans
    ((hsum.tsum_le_tsum hbound hscale.summable).trans_eq hscale.tsum_eq)

private theorem power_loss_le (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (j : ℕ) :
    1 - u ^ j ≤ (j : ℝ) * (1 - u) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp := pow_le_one₀ hu hu1 (n := j)
    calc
      _ = (1 - u ^ j) + u ^ j * (1 - u) := by rw [pow_succ]; ring
      _ ≤ (j : ℝ) * (1 - u) + 1 * (1 - u) :=
        add_le_add ih (mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hu1))
      _ = _ := by push_cast; ring

theorem finite_mean_field_bound (rates : Rates) (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hmean : Summable (fun j : ℕ => (j + 1 : ℝ) * rates.birth j)) :
    -realBranch rates u ≤ (∑' j : ℕ, (j + 1 : ℝ) * rates.birth j) * (1 - u) := by
  let loss (j : ℕ) := rates.birth j * (1 - u ^ (j + 1))
  have hnonneg (j : ℕ) : 0 ≤ loss j :=
    mul_nonneg (rates.birth_nonneg j) (sub_nonneg.mpr (pow_le_one₀ hu hu1))
  have hterm (j : ℕ) : loss j ≤ ((j + 1 : ℝ) * rates.birth j) * (1 - u) := by
    have h := mul_le_mul_of_nonneg_left (power_loss_le u hu hu1 (j + 1)) (rates.birth_nonneg j)
    rw [Nat.cast_add, Nat.cast_one] at h
    dsimp [loss]
    convert h using 1 <;> ring
  have hs := Summable.of_nonneg_of_le hnonneg hterm (hmean.mul_right (1 - u))
  have hbirth : Summable (fun j => rates.birth j * u ^ (j + 1)) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (rates.birth_nonneg j) (pow_nonneg hu _))
      (fun j => mul_le_of_le_one_right (rates.birth_nonneg j) (pow_le_one₀ hu hu1))
      rates.birth_hasSum.summable
  have hsum : (∑' j, loss j) = rates.total - realBirth rates u := by
    simp only [loss, mul_sub, mul_one, realBirth,
      rates.birth_hasSum.summable.tsum_sub hbirth, rates.birth_hasSum.tsum_eq]
  have hle := (hs.tsum_le_tsum hterm (hmean.mul_right (1 - u))).trans_eq
    (hmean.hasSum.mul_right (1 - u)).tsum_eq
  rw [hsum] at hle
  have hn : 0 ≤ rates.total - realBirth rates u := hsum ▸ tsum_nonneg hnonneg
  unfold realBranch
  nlinarith only [hle, mul_le_of_le_one_left hn hu1,
    mul_nonneg rates.death_pos.le (sub_nonneg.mpr hu1)]

theorem marked_law_split (rates : Rates) (retained : Prefix) (t : ℝ) (z : ℂ)
    (hs : Summable (fun k => (markedProbability rates retained .survives t k : ℂ) * z ^ k))
    (hd : Summable (fun k => (markedProbability rates retained .dead t k : ℂ) * z ^ k)) :
    familyFlow rates retained t z =
      markedPGF rates retained .survives t z + markedPGF rates retained .dead t z := by
  unfold familyFlow markedPGF
  simp only [Complex.ofReal_add, add_mul]
  exact hs.tsum_add hd

theorem sample_point_norm (rho : ℝ) (M i : ℕ) (hr : 0 ≤ rho) :
    ‖samplePoint rho M i‖ = rho := by
  unfold samplePoint
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, Complex.norm_exp]
  simp [Complex.div_re, Complex.mul_re, Complex.mul_im]

theorem fourier_sample_error (rho : ℝ) (M k : ℕ) (hr : 0 < rho) (hM : 0 < M)
    (δ : ℝ) (samples reference : ℕ → ℂ)
    (hs : ∀ i < M, ‖samples i - reference i‖ ≤ δ) :
    ‖fourierCoefficient rho M k samples - fourierCoefficient rho M k reference‖ ≤
      (rho ^ k)⁻¹ * δ := by
  unfold fourierCoefficient
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.le, Complex.norm_natCast]
  have hbound : ‖∑ i ∈ Finset.range M,
      (samples i * Complex.exp (-2 * Real.pi * Complex.I * k * i / M) -
        reference i * Complex.exp (-2 * Real.pi * Complex.I * k * i / M))‖ ≤ M * δ := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range M, δ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← sub_mul, norm_mul, Complex.norm_exp]
        have hreal : (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (i : ℂ) / (M : ℂ)).re = 0 := by
          simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
        rw [hreal, Real.exp_zero, mul_one]
        exact hs i (Finset.mem_range.mp hi)
      _ = _ := by simp
  calc
    _ ≤ (rho ^ k * (M : ℝ))⁻¹ * (M * δ) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by field_simp [hr.ne', show (M : ℝ) ≠ 0 by exact_mod_cast hM.ne']

theorem fourier_alias_tail_bound (c : ℕ → ℝ) (hc : Summable c) (hn : ∀ k, 0 ≤ c k)
    (hmass : ∑' k, c k ≤ 1) (rho : ℝ) (hr : 0 ≤ rho) (hhi : rho ≤ 1)
    (M k : ℕ) (hM : 0 < M) :
    (∑' j : ℕ, c (k + (j + 1) * M) * rho ^ ((j + 1) * M)) ≤ rho ^ M := by
  let index (j : ℕ) := k + (j + 1) * M
  have hi : Function.Injective index := by
    intro i j hij
    simp only [index, Nat.add_right_inj] at hij
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hM hij)
  have hs : Summable (fun j => c (index j)) := hc.comp_injective hi
  have hb (j : ℕ) : c (index j) * rho ^ ((j + 1) * M) ≤ c (index j) * rho ^ M :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hhi (by
      calc
        M = 1 * M := (Nat.one_mul M).symm
        _ ≤ (j + 1) * M := Nat.mul_le_mul_right M (by omega))) (hn _)
  have hq := Summable.of_nonneg_of_le (fun j => mul_nonneg (hn _) (pow_nonneg hr _)) hb
    (hs.mul_right (rho ^ M))
  have hsub : (∑' j, c (index j)) ≤ 1 :=
    (Summable.tsum_le_tsum_of_inj index hi (fun j _ => hn j) (fun _ => le_rfl) hs hc).trans hmass
  calc
    _ ≤ ∑' j, c (index j) * rho ^ M := hq.tsum_le_tsum hb (hs.mul_right _)
    _ = (∑' j, c (index j)) * rho ^ M := (hs.hasSum.mul_right _).tsum_eq
    _ ≤ rho ^ M := mul_le_of_le_one_left (pow_nonneg hr _) hsub

theorem fourier_root_filter (M n : ℕ) (hM : 0 < M) :
    (∑ i ∈ Finset.range M, ((Complex.exp (2 * Real.pi * Complex.I / M)) ^ n) ^ i) =
      if M ∣ n then (M : ℂ) else 0 := by
  let root := Complex.exp (2 * Real.pi * Complex.I / M)
  have hroot : IsPrimitiveRoot root M := Complex.isPrimitiveRoot_exp M hM.ne'
  change (∑ i ∈ Finset.range M, (root ^ n) ^ i) = _
  by_cases h : M ∣ n
  · rw [ite_eq_left h, (hroot.pow_eq_one_iff_dvd n).mpr h]
    simp
  · rw [ite_eq_right h]
    have hpower : (root ^ n) ^ M = 1 := by rw [← pow_mul, mul_comm, pow_mul, hroot.pow_eq_one, one_pow]
    have hne : root ^ n - 1 ≠ 0 := sub_ne_zero.mpr (fun he => h ((hroot.pow_eq_one_iff_dvd n).mp he))
    exact (mul_eq_zero.mp (by simpa [hpower] using geom_sum_mul (root ^ n) M)).resolve_right hne

theorem coefficient_error_of_alias (c : ℕ → ℝ) (hc : Summable c) (hn : ∀ j, 0 ≤ c j)
    (hmass : ∑' j, c j ≤ 1) (rho : ℝ) (hr : 0 < rho) (hhi : rho ≤ 1)
    (M k : ℕ) (hM : 0 < M) (W δ : ℝ) (samples truncated full : ℕ → ℂ)
    (hprefix : ∀ i < M, ‖truncated i - full i‖ ≤ W)
    (hsample : ∀ i < M, ‖samples i - truncated i‖ ≤ δ)
    (halias : fourierCoefficient rho M k full - (c k : ℂ) =
      ((∑' j : ℕ, c (k + (j + 1) * M) * rho ^ ((j + 1) * M)) : ℝ)) :
    ‖fourierCoefficient rho M k samples - (c k : ℂ)‖ ≤
      rho ^ M + (rho ^ k)⁻¹ * (W + δ) := by
  have hs (i : ℕ) (hi : i < M) : ‖samples i - full i‖ ≤ W + δ := by
    calc
      _ ≤ ‖samples i - truncated i‖ + ‖truncated i - full i‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ _ := by linarith [hprefix i hi, hsample i hi]
  have he := fourier_sample_error rho M k hr hM (W + δ) samples full hs
  have htail := fourier_alias_tail_bound c hc hn hmass rho hr.le hhi M k hM
  have hnonneg : 0 ≤ ∑' j : ℕ, c (k + (j + 1) * M) * rho ^ ((j + 1) * M) :=
    tsum_nonneg (fun j => mul_nonneg (hn _) (pow_nonneg hr.le _))
  have ha : ‖fourierCoefficient rho M k full - (c k : ℂ)‖ ≤ rho ^ M := by
    rw [halias, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact htail
  calc
    _ ≤ ‖fourierCoefficient rho M k samples - fourierCoefficient rho M k full‖ +
        ‖fourierCoefficient rho M k full - (c k : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ _ := by linarith

end ArbitraryBirthChallenge
