module

public import I2Moments.Defs
import all I2Moments.Defs

public noncomputable section
namespace I2Moments

open Filter Topology
open scoped BigOperators

private def centralMass (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4^n

private theorem centralMass_nonneg (n : ℕ) : 0 ≤ centralMass n := by
  unfold centralMass
  positivity

private theorem centralMass_succ (n : ℕ) :
    centralMass (n+1) = centralMass n * ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) := by
  have he := Nat.succ_mul_centralBinom_succ n
  have hcast : ((n : ℝ) + 1) * ↑(n+1 : ℕ).centralBinom =
      2 * (2 * (n : ℝ)+1) * (n.centralBinom : ℝ) := by exact_mod_cast he
  have hpow : (4 : ℝ)^n ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold centralMass
  rw [pow_succ]
  field_simp
  linarith

private theorem catalan_mass_difference (n : ℕ) :
    uncond n = centralMass n - centralMass (n+1) := by
  have hcat : cath n = catalan n := (catalan_eq_centralBinom_div n).symm
  have hc : (catalan n : ℝ) * ((n : ℝ)+1) = n.centralBinom := by
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_inj, catalan_eq_centralBinom_div]
    exact Nat.div_mul_cancel (Nat.succ_dvd_centralBinom n)
  have hpow : (4 : ℝ)^n ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [centralMass_succ, uncond, hcat, centralMass]
  field_simp
  linarith

private theorem centralMass_sq_le (n : ℕ) :
    centralMass n ^ 2 ≤ 1/((n : ℝ)+1) := by
  induction n with
  | zero => norm_num [centralMass, Nat.centralBinom]
  | succ n ih =>
    rw [centralMass_succ, mul_pow, Nat.cast_succ]
    apply le_trans (mul_le_mul_of_nonneg_right ih (sq_nonneg _))
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn1 : 0 < (n : ℝ)+1 := by positivity
    have hn2 : 0 < (n : ℝ)+1+1 := by positivity
    field_simp
    nlinarith

private theorem centralMass_limit : Tendsto centralMass atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => 1/((n : ℝ)+1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hd
  have hs : Tendsto (fun n : ℕ => Real.sqrt (1/((n : ℝ)+1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs centralMass_nonneg
  intro n
  exact (Real.le_sqrt (centralMass_nonneg n) (by positivity)).mpr (centralMass_sq_le n)

theorem uncond_hasSum : HasSum uncond 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (f := uncond) (fun n => by unfold uncond; positivity) 1).2
  have hs : Tendsto (fun n => 1 - centralMass n) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub centralMass_limit
  apply hs.congr
  intro n
  simp only [catalan_mass_difference]
  rw [Finset.sum_range_sub' centralMass n]
  norm_num [centralMass, Nat.centralBinom]

private def contribution (a b : ℕ) : ℝ :=
  uncond a * uncond b * (|(a : ℝ)-b| / (a+b : ℕ))

private theorem uncond_nonneg (n : ℕ) : 0 ≤ uncond n := by unfold uncond; positivity

private theorem contribution_nonneg (a b : ℕ) : 0 ≤ contribution a b := by
  exact mul_nonneg (mul_nonneg (uncond_nonneg a) (uncond_nonneg b))
    (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))

private theorem contribution_le (a b : ℕ) : contribution a b ≤ uncond a * uncond b := by
  unfold contribution
  apply mul_le_of_le_one_right (mul_nonneg (uncond_nonneg a) (uncond_nonneg b))
  by_cases h : a+b = 0
  · simp [h]
  have hp : (0 : ℝ) < ((a+b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  apply (div_le_iff₀ hp).mpr
  push_cast
  rw [one_mul, abs_le]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  exact ⟨by linarith, by linarith⟩

private theorem row_summable (a : ℕ) : Summable (contribution a) :=
  .of_nonneg_of_le (contribution_nonneg a) (contribution_le a) (uncond_hasSum.summable.mul_left _)

private theorem row_le (a : ℕ) : (∑' b, contribution a b) ≤ uncond a := by
  calc
    _ ≤ ∑' b, uncond a * uncond b :=
      Summable.tsum_le_tsum (contribution_le a) (row_summable a) (uncond_hasSum.summable.mul_left _)
    _ = uncond a := by rw [tsum_mul_left, uncond_hasSum.tsum_eq, mul_one]

private theorem uncond_zero : uncond 0 = 1/2 := by norm_num [uncond, cath]

private theorem tail_mass : (∑' a : ℕ, uncond (a+1)) = 1/2 := by
  have h := uncond_hasSum.summable.tsum_eq_zero_add
  rw [uncond_hasSum.tsum_eq, uncond_zero] at h
  linarith

private theorem row_zero : (∑' b, contribution 0 b) = 1/4 := by
  rw [(row_summable 0).tsum_eq_zero_add]
  have he (b : ℕ) : contribution 0 (b+1) = (1/2) * uncond (b+1) := by
    have hn : (↑(b+1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp : 0 ≤ (↑(b+1 : ℕ) : ℝ) := Nat.cast_nonneg _
    unfold contribution
    rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hp, zero_add, div_self hn, mul_one, uncond_zero]
  simp_rw [he, tsum_mul_left, tail_mass]
  norm_num [contribution]

private theorem col_zero (a : ℕ) : contribution (a+1) 0 = (1/2)*uncond (a+1) := by
  have hn : (↑(a+1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp : 0 ≤ (↑(a+1 : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold contribution
  rw [Nat.cast_zero, sub_zero, abs_of_nonneg hp, Nat.add_zero, div_self hn, mul_one, uncond_zero, mul_comm]

theorem uniformCenterLower : (97/192 : ℝ) ≤ alpha .uniform := by
  let tailRow (a : ℕ) := ∑' b, contribution (a+1) (b+1)
  have htail (a : ℕ) : Summable (fun b => contribution (a+1) (b+1)) :=
    (summable_nat_add_iff 1).mpr (row_summable (a+1))
  have htail_nonneg (a : ℕ) : 0 ≤ tailRow a := tsum_nonneg (fun b => contribution_nonneg _ _)
  have hra (a : ℕ) : (∑' b, contribution (a+1) b) = (1/2)*uncond (a+1) + tailRow a := by
    rw [(row_summable (a+1)).tsum_eq_zero_add, col_zero]
  have hs : Summable (fun a : ℕ => uncond (a+1)) :=
    (summable_nat_add_iff 1).mpr uncond_hasSum.summable
  have hrs : Summable (fun a => ∑' b, contribution a b) :=
    .of_nonneg_of_le (fun a => tsum_nonneg (contribution_nonneg a)) row_le uncond_hasSum.summable
  have hts : Summable tailRow := .of_nonneg_of_le htail_nonneg (fun a => by
    have h := row_le (a+1)
    rw [hra] at h
    linarith [uncond_nonneg (a+1)]) hs
  have he (a b : ℕ) : contribution (a+1) (b+1) ≤ tailRow a := by
    simpa using (htail a).sum_le_tsum {b} (fun b _ => contribution_nonneg _ _)
  have hb : (1/192 : ℝ) ≤ ∑' a, tailRow a := calc
    _ = contribution 1 2 + contribution 2 1 := by norm_num [contribution, uncond, cath, Nat.choose]
    _ ≤ tailRow 0 + tailRow 1 := add_le_add (he 0 1) (he 1 0)
    _ ≤ _ := by simpa using hts.sum_le_tsum {0,1} (fun a _ => htail_nonneg a)
  change (97/192 : ℝ) ≤ ∑' a, ∑' b, contribution a b
  rw [hrs.tsum_eq_zero_add, row_zero]
  simp_rw [hra]
  rw [Summable.tsum_add (hs.mul_left (1/2)) hts, tsum_mul_left, tail_mass]
  linarith

end I2Moments
