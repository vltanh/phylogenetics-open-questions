module

public import OrientedBlocks.Pgf

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {f : Mass} {z : ℝ} {m : ℕ}

theorem nongeometric_varies (hf : positiveLength f)
    (h : ∃ m, minSupport f m ∧ nonGeometric f m) : varies f := by
  obtain ⟨m,hm,ng⟩ := h
  refine ⟨m,hm,?_⟩
  by_contra! he
  have hz (i : ℕ) (hi : i ≠ m) : f i = 0 := by
    rcases lt_or_gt_of_ne hi with hlt|hlt
    · exact hm.2.2 i hlt
    exact le_antisymm (he i hlt) (hf.1.1 i)
  have hone := hf.1.2.2
  rw [tsum_eq_single m hz] at hone
  apply ng
  refine ⟨0,le_rfl,zero_lt_one,fun z _ => ?_⟩
  rw [pgf,tsum_eq_single m (fun i hi => by simp [hz i hi])]
  simp [hone]

theorem leading_strict (hf : positiveLength f) (hm : minSupport f m)
    (hmore : ∃ k > m, 0 < f k) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    0 < pgf f z ∧ pgf f z < z^m := by
  have hs := pgf_sum hf.1 (Set.Ioo_subset_Icc_self hz)
  have hb (i) : f i * z^i ≤ f i * z^m := by
    rcases lt_or_ge i m with h|h
    · simp [hm.2.2 i h]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz.1.le hz.2.le h) (hf.1.1 i)
  obtain ⟨k,hk,hp⟩ := hmore
  have hpw : z^k < z^m := by
    rw [← Nat.sub_add_cancel hk.le,pow_add]
    exact mul_lt_of_lt_one_left (pow_pos hz.1 _) (pow_lt_one₀ hz.1.le hz.2
      (Nat.sub_pos_of_lt hk).ne')
  have hlt := hs.summable.tsum_lt_tsum hb (i := k) (mul_lt_mul_of_pos_left hpw hp)
    (hf.1.2.1.mul_right (z^m))
  rw [tsum_mul_right,hf.1.2.2,one_mul] at hlt
  exact ⟨lt_of_lt_of_le (mul_pos hm.2.1 (pow_pos hz.1 m)) (hs.summable.le_tsum m
    (fun i _ => mul_nonneg (hf.1.1 _) (pow_nonneg hz.1.le i))),hlt⟩

theorem scaled_limit (hf : probabilityMass f) (hm : minSupport f m)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun w : ℝ => pgf f (z*w) / w^m) (𝓝[>] 0) (𝓝 (f m * z^m)) := by
  have hmul : Tendsto (fun w : ℝ => z*w) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x := z)).mul
        (show Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact mul_pos hz.1 hw
  apply (((tail_limit hf m).comp hmul).mul_const (z^m)).congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with w hw
  have hzw : z*w ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(mul_pos hz.1 hw.1).le,(mul_lt_of_lt_one_right hz.1 hw.2).le.trans hz.2.le⟩
  simp only [Function.comp_apply]
  rw [leading hf hm.2.2 hzw,mul_pow,← mul_assoc,mul_div_cancel_right₀ _ (pow_pos hw.1 m).ne']

theorem unscaled_limit (hf : probabilityMass f) (hm : minSupport f m) :
    Tendsto (fun w : ℝ => pgf f w / w^m) (𝓝[>] 0) (𝓝 (f m)) := by
  apply (tail_limit hf m).congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with w hw
  rw [leading hf hm.2.2 (Set.Ioo_subset_Icc_self hw),mul_div_cancel_right₀ _ (pow_pos hw.1 m).ne']

theorem covar_eventually (hf : positiveLength f) (hv : varies f)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, 0 < covar f z w := by
  obtain ⟨m,hm,hmore⟩ := hv
  have hlt := (leading_strict hf hm hmore hz).2
  have le : 0 < f m * z^m - pgf f z * f m := by
    linarith [mul_lt_mul_of_pos_left hlt hm.2.1]
  have h := (scaled_limit hf.1 hm hz).sub ((unscaled_limit hf.1 hm).const_mul (pgf f z))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,h.eventually_const_lt le] with w hw hk
  simp only [← mul_div_assoc,← sub_div] at hk
  rw [lt_div_iff₀ (pow_pos hw.1 m),zero_mul] at hk
  exact hk

end OrientedBlocks
