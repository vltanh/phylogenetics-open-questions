module
public import Growth.Scaling
public import Growth.Lower
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! # From the finite estimates to the exponential growth constant -/
@[expose] public section
namespace LeafGrowth
open Filter Topology

/-- Explicit two-sided exponential bounds used for the growth order and the nth-root limit. -/
theorem finite_growth_bounds_of_upper
    (upper : ∀ t, 10 ≤ leaves t → 49*((deck t).card + 1 : ℝ) ≤ 32*p^(leaves t))
    (n : ℕ) (hn : 10 ≤ n) :
    (p^16)⁻¹ * p^n ≤ extremal n ∧ extremal n ≤ p^n := by
  let S := {s : ℝ | ∃ t : Tree, leaves t = n ∧ s = (deck t).card}
  have hupper (s : ℝ) (hs : s ∈ S) : s ≤ p^n := by
    obtain ⟨t, hsize, rfl⟩ := hs
    have h := upper t (hsize ▸ hn)
    rw [hsize] at h
    have hp := pow_nonneg p_pos.le n
    linarith
  obtain ⟨t, ht, hcount⟩ := lower_witness n (by omega)
  have hmem : ((deck t).card : ℝ) ∈ S := ⟨t, ht, rfl⟩
  change _ ≤ sSup S ∧ sSup S ≤ _
  refine ⟨?_, csSup_le ⟨_, hmem⟩ hupper⟩
  apply le_trans _ (le_csSup ⟨_, hupper⟩ hmem)
  have hexp : n ≤ 10*((n-7)/10)+16 := by omega
  have hpow := pow_le_pow_right₀ p_ge_one hexp
  rw [pow_add, pow_mul, p_ten] at hpow
  have hcast : (65:ℝ)^((n-7)/10) ≤ (deck t).card := by exact_mod_cast hcount
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ (pow_pos p_pos 16)).mpr (hpow.trans (by gcongr))

private theorem root_pow (n : ℕ) (hn : 0 < n) : (p^n)^(1/(n:ℝ)) = p := by
  rw [← Real.rpow_natCast_mul p_pos.le, mul_one_div_cancel, Real.rpow_one]
  exact_mod_cast hn.ne'

theorem growth_of_bound
    (upper : ∀ t, 10 ≤ leaves t → 49*((deck t).card + 1 : ℝ) ≤ 32*p^(leaves t)) :
    Tendsto (fun n : ℕ => (extremal n) ^ (1 / (n : ℝ))) atTop (𝓝 p) := by
  let c := (p^16)⁻¹
  have hc : 0 < c := inv_pos.mpr (pow_pos p_pos 16)
  have hz : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto (fun n : ℕ => c^(1/(n:ℝ))*p) atTop (𝓝 p) := by
    have h := ((Real.continuousAt_const_rpow (a:=c) (b:=0) hc.ne').tendsto.comp hz).mul
      (tendsto_const_nhds (x:=p))
    simpa [Function.comp_def] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim (tendsto_const_nhds (x:=p))
  · filter_upwards [eventually_ge_atTop (10:ℕ)] with n hn
    obtain ⟨lo, _⟩ := finite_growth_bounds_of_upper upper n hn
    have h := Real.rpow_le_rpow (mul_nonneg hc.le (pow_nonneg p_pos.le n)) lo
      (by positivity : 0 ≤ 1/(n:ℝ))
    rwa [Real.mul_rpow hc.le (pow_nonneg p_pos.le n), root_pow n (by omega)] at h
  · filter_upwards [eventually_ge_atTop (10:ℕ)] with n hn
    obtain ⟨lo, hi⟩ := finite_growth_bounds_of_upper upper n hn
    have hnonneg := (mul_nonneg hc.le (pow_nonneg p_pos.le n)).trans lo
    have h := Real.rpow_le_rpow hnonneg hi (by positivity : 0 ≤ 1/(n:ℝ))
    rwa [root_pow n (by omega)] at h
end LeafGrowth
