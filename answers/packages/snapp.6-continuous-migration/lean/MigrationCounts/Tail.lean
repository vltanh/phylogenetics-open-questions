module

public import MigrationCounts.Poisson
public import MigrationCounts.TruncationDefs

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

open Filter Topology

variable {q : ℝ} {K : ℕ}

theorem ratio_nn (hq : 0 ≤ q) (K : ℕ) : 0 ≤ ratio q K := by
  unfold ratio
  positivity

theorem wt_next (q : ℝ) (k : ℕ) :
    wt q (k+1) = wt q k * (q / ((k:ℝ)+1)) := by
  rw [wt, wt, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [div_eq_mul_inv, mul_inv]
  ring

theorem geometric_tail (hq : 0 ≤ q) (K j : ℕ) :
    wt q (j + (K+1)) ≤ wt q (K+1) * ratio q K ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add, wt_next, pow_succ, ← mul_assoc]
    apply mul_le_mul ih _ (div_nonneg hq (by positivity)) (le_trans (wt_nn hq _) ih)
    unfold ratio
    push_cast
    exact div_le_div_of_nonneg_left hq (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) j)])

theorem omitted_mass (hq : 0 ≤ q) (hK : ratio q K < 1) :
    Real.exp q - prefixMass q K ∈ Set.Icc (0:ℝ) (tailCap q K) := by
  have hs := (weights q).summable
  have hh := hs.sum_add_tsum_nat_add (K+1)
  rw [(weights q).tsum_eq] at hh
  rw [← hh, prefixMass, add_sub_cancel_left]
  have hg := (hasSum_geometric_of_lt_one (ratio_nn hq K) hK).mul_left (wt q (K+1))
  have ht := (summable_nat_add_iff (K+1)).mpr hs
  refine ⟨tsum_nonneg (fun _ => wt_nn hq _), ?_⟩
  rw [tailCap, div_eq_mul_inv, ← hg.tsum_eq]
  exact ht.tsum_le_tsum (geometric_tail hq K) hg.summable

theorem cap_nn (hq : 0 ≤ q) (hK : ratio q K < 1) : 0 ≤ tailCap q K := by
  exact div_nonneg (wt_nn hq _) (sub_nonneg.mpr hK.le)

theorem mass_ge (hq : 0 ≤ q) (K : ℕ) : 1 ≤ prefixMass q K := by
  have he : wt q 0 = 1 := by simp [wt]
  rw [← he]
  exact single_le_sum (fun k _ => wt_nn hq k) (by simp)

theorem normalizer_pos (hq : 0 ≤ q) (hK : ratio q K < 1) : 0 < normalizer q K := by
  exact add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (mass_ge hq K)) (cap_nn hq hK)

theorem normalizer_ge (hq : 0 ≤ q) (hK : ratio q K < 1) : Real.exp q ≤ normalizer q K := by
  unfold normalizer
  linarith [(omitted_mass hq hK).2]

theorem ratio_limit (q : ℝ) : Tendsto (ratio q) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_atTop_mono (fun k => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
    tendsto_natCast_atTop_atTop

theorem cap_limit (q : ℝ) : Tendsto (tailCap q) atTop (𝓝 0) := by
  have h := (weights q).summable.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have ht := h.div (tendsto_const_nhds.sub (ratio_limit q)) (by norm_num : (1:ℝ) - 0 ≠ 0)
  rw [zero_div] at ht
  exact ht

theorem allowance_limit (hq : 0 ≤ q) : Tendsto (allowance q) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (cap_limit q)
  · filter_upwards [(ratio_limit q).eventually (gt_mem_nhds zero_lt_one)] with k hk
    exact div_nonneg (cap_nn hq hk) (normalizer_pos hq hk).le
  filter_upwards [(ratio_limit q).eventually (gt_mem_nhds zero_lt_one)] with k hk
  exact div_le_self (cap_nn hq hk) ((Real.one_le_exp hq).trans (normalizer_ge hq hk))

end MigrationCounts
