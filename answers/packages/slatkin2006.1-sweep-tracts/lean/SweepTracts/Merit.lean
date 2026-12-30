module

public import SweepTracts.SelectionOdds

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable (n : ℕ) (w : ℝ) (k : ℕ) (hn : 0 < n) (hw : 1 < w)
variable (K : ℝ) (hk₀ : 0 < K) (hk₁ : w+1 < (w-1)*K)

include hn hw in
/-- `lem:counts` Supermartingale inequality for the power of relative fitness. -/
theorem fitness_moment (hk : k ≤ n) :
    ∑ i ∈ Finset.range (n+1), offspringLaw n w k i * (1/w)^i ≤ (1/w)^k := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hw' : 0 < w := by linarith
  have hw₁ : 0 < w-1 := sub_pos.mpr hw
  let M := (n+(w-1)*k)/n
  have hp : 0 < M := by unfold M; positivity
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hw' hp)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos one_pos hp)
  rw [Real.log_div hw'.ne' hp.ne'] at h₁
  rw [Real.log_div one_ne_zero hp.ne',Real.log_one] at h₂
  have he : k*(w/M-1) + (n-k:ℝ)*(1/M-1) = 0 := by
    unfold M
    field_simp
    ring
  have hm : k*Real.log w ≤ n*Real.log M := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hk'), he]
  have ht : share n w k*(1/w)+(1-share n w k) = 1/M := by
    unfold share M
    field_simp
    ring
  unfold offspringLaw
  rw [offspring_pgf,ht,← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,one_div,one_div,Real.log_inv,Real.log_inv]
  linarith

include hw hk₀ hk₁ in
theorem positive_gap : 0 < driftGap w K := by
  have hw' : 0 < w := by linarith
  apply Real.log_pos
  field_simp
  linarith

include hw in
theorem gap_mono (i j : ℝ) (hi : 0 < i) (hj : i ≤ j) : driftGap w i ≤ driftGap w j := by
  have hw' : 0 < w := by linarith
  have hj' := hi.trans_le hj
  apply Real.log_le_log (by positivity)
  field_simp
  linarith

include hw in
theorem gap_minimum (hk : 0 < k) : -Real.log 2 ≤ driftGap w k := by
  rw [← Real.log_inv]
  have hw' : 0 < w := by linarith
  refine le_trans ?_ (gap_mono w hw 1 (k:ℝ) one_pos (by exact_mod_cast hk))
  apply Real.log_le_log (by norm_num)
  field_simp
  linarith

include hw hk₀ hk₁ in
/-- `lem:counts` Uniform drift up to absorption. -/
theorem merit_increase (hk : 0 < k) (hk' : k < n) (hn' : 2*K ≤ n) :
    merit n w K k + driftGap w K ≤
      ∑ i ∈ Finset.range (n+1), offspringLaw n w k i * merit n w K i := by
  have hn := hk.trans hk'
  have hp₁ : 0 < share n w k := by
    have hw' : 0 < w := by linarith
    have hw₁ : 0 < w-1 := sub_pos.mpr hw
    unfold share
    positivity
  have hp₂ := (share_range n w k hn hw hk'.le).2
  have hodd := (drift_comparison n w k hw hk hk').trans (odds_growth n _ hp₁ hp₂)
  have hd := positive_gap w hw K hk₀ hk₁
  have hb : 0 ≤ bonus w K := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold bonus
    positivity
  have hm : ∑ i ∈ Finset.range (n+1), offspringLaw n w k i * merit n w K i =
      (∑ i ∈ Finset.range (n+1), offspring n (share n w k) i * odds n i) +
        offspringLaw n w k 0 * bonus w K := by
    simp [merit,offspringLaw,mul_add,Finset.sum_add_distrib,mul_ite]
  rw [hm,merit,ite_eq_right hk.ne',add_zero]
  by_cases h : K ≤ k
  · exact le_trans (add_le_add_right (gap_mono w hw _ _ hk₀ h) _) (hodd.trans (le_add_of_nonneg_right
      (mul_nonneg (offspring_nonneg n _ hp₁.le hp₂ 0) hb)))
  · have he := mul_le_mul_of_nonneg_right (extinction n w k hw K hk' (le_of_not_ge h) hn') hb
    have he' : Real.exp (-2*w*K)*bonus w K = driftGap w K + Real.log 2 := by
      unfold bonus
      rw [mul_left_comm,← Real.exp_add,show -2*w*K+2*w*K = 0 by ring, Real.exp_zero,mul_one]
    rw [he'] at he
    linarith only [he,hodd,gap_minimum w k hw hk]

end SweepTracts
