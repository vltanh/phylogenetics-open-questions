module
public import BipartitionCover.SecondMoment
@[expose] public section
namespace BipartitionCover
open scoped BigOperators

lemma log_one_sub_lower {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1/2) :
    -2*u ≤ Real.log (1-u) := by
  have hpos : 0 < 1-u := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have hinv : (1-u)⁻¹-1 ≤ 2*u := by
    rw [inv_eq_one_div]
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hpos).mpr
    nlinarith
  linarith

/-- The logarithmic sample regime implies the two finite second-moment conditions. -/
theorem logarithmic_obstruction_conditions (k : ℕ) {L u m : ℝ}
    (hL : 16 ≤ L) (hu0 : 0 ≤ u) (hu : u ≤ 1/2) (hm : 0 < m)
    (hk : (k:ℝ)*u ≤ Real.log L/4) (hLm : Real.log L ≤ m/16) :
    4 ≤ L*(1-u)^k ∧ (1+8*u/m)^k ≤ 5/4 := by
  have hLp : 0 < L := by linarith
  have hbase : 0 < 1-u := by linarith
  have hlow := log_one_sub_lower hu0 hu
  have hmul := mul_le_mul_of_nonneg_left hlow (show (0:ℝ) ≤ k by positivity)
  have hlogL : Real.log 16 ≤ Real.log L := Real.log_le_log (by norm_num) hL
  have hlog16 : Real.log 16 = 2*Real.log 4 := by
    rw [show (16:ℝ) = (4:ℝ)^2 by norm_num, Real.log_pow]
    norm_num
  constructor
  · apply (Real.log_le_log_iff (by norm_num) (mul_pos hLp (pow_pos hbase k))).mp
    rw [Real.log_mul (ne_of_gt hLp) (pow_ne_zero _ (ne_of_gt hbase)), Real.log_pow]
    nlinarith [hlogL, hlog16, hmul]
  · have hfactor : 0 < 1+8*u/m := by positivity
    apply (Real.log_le_log_iff (pow_pos hfactor k) (by norm_num)).mp
    rw [Real.log_pow]
    have hlog := Real.log_le_sub_one_of_pos hfactor
    have hscale := mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ k by positivity)
    have hku : (k:ℝ)*(8*u/m) ≤ 1/8 := by
      have hh : 64*(k:ℝ)*u ≤ m := by nlinarith [hk, hLm]
      have hdiv : 8*(k:ℝ)*u/m ≤ 1/8 := (div_le_iff₀ hm).mpr (by nlinarith [hh])
      convert hdiv using 1
      ring
    have hquarter : (1/8:ℝ) ≤ Real.log (5/4) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (5/4:ℝ)⁻¹)
      rw [Real.log_inv] at h
      norm_num at h
      linarith
    linarith

/-- Exponential form of the finite union bound. -/
theorem cover_exponential_bound {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) (ρ : ℝ)
    (hρ : 0 ≤ 1-ρ) (hfloor : ∀ i, missingMass μ hits i ≤ 1-ρ) :
    failure μ hits k ≤ (Fintype.card I:ℝ)*Real.exp (-(k:ℝ)*ρ) := by
  have h := cover_uniform_bound μ hits k ρ hρ hfloor
  have he : 1-ρ ≤ Real.exp (-ρ) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-ρ)
  have hp := pow_le_pow_left₀ hρ he k
  rw [← Real.exp_natCast_mul] at hp
  have hm := mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ Fintype.card I by positivity)
  simpa [mul_neg, neg_mul] using le_trans h hm

/-- Single-split confidence obstruction, using the exact independent-locus absence law. -/
theorem confidence_obstruction (k : ℕ) {q u δ : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1/2) (hu : 2*q ≤ u)
    (_hδ : 0 < δ) (hprob : (1-q)^k ≤ δ) :
    Real.log (1/δ) ≤ (k:ℝ)*u := by
  have hbase : 0 < 1-q := by linarith
  have hl := Real.log_le_log (pow_pos hbase k) hprob
  rw [Real.log_pow] at hl
  have hb := log_one_sub_lower hq0 hq
  have hm := mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ k by positivity)
  have hu' := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ k by positivity)
  rw [one_div, Real.log_inv]
  nlinarith

end BipartitionCover
