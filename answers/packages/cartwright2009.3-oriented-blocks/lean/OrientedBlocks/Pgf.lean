module

public import OrientedBlocks.PgfDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {f : Mass} {z : ℝ}

theorem pgf_sum (hf : probabilityMass f) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k => f k * z^k) (pgf f z) :=
  (Summable.of_nonneg_of_le (fun k => mul_nonneg (hf.1 k) (pow_nonneg hz.1 k))
    (fun k => mul_le_of_le_one_right (hf.1 k) (pow_le_one₀ hz.1 hz.2)) hf.2.1).hasSum

theorem pgf_zero (f : Mass) : pgf f 0 = f 0 := by
  rw [pgf,tsum_eq_single 0 (fun i hi => by simp [zero_pow hi])]
  simp

theorem pgf_one (hf : probabilityMass f) : pgf f 1 = 1 := by simp [pgf,hf.2.2]

theorem pgf_range (hf : probabilityMass f) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    pgf f z ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg (fun i => mul_nonneg (hf.1 _) (pow_nonneg hz.1 _)),?_⟩
  exact hasSum_le (fun i => mul_le_of_le_one_right (hf.1 i) (pow_le_one₀ hz.1 hz.2))
    (pgf_sum hf hz) (hf.2.1.hasSum_iff.mpr hf.2.2)

theorem pgf_cont {f : Mass} (hn : ∀ i, 0 ≤ f i) (hf : Summable f) :
    ContinuousOn (pgf f) (Set.Icc (0 : ℝ) 1) := by
  apply continuousOn_tsum (f := fun i t => f i * t ^ i) (fun i => by fun_prop) hf
  intro i x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn i) (pow_nonneg hx.1 _))]
  exact mul_le_of_le_one_right (hn i) (pow_le_one₀ hx.1 hx.2)

theorem pgf_strict (hf : probabilityMass f) (hn : ∃ n > 0, 0 < f n) :
    StrictMonoOn (pgf f) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  obtain ⟨n,hn,h⟩ := hn
  exact (pgf_sum hf hx).summable.tsum_lt_tsum
    (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy.le _) (hf.1 i))
    (i := n) (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1 hn.ne') h)
    (pgf_sum hf hy).summable

theorem tail_zero (f : Mass) (m : ℕ) : tailPgf f m 0 = f m := by simp [tailPgf,pgf_zero]

theorem tail_limit (hf : probabilityMass f) (m : ℕ) :
    Tendsto (tailPgf f m) (𝓝[>] 0) (𝓝 (f m)) := by
  have hc : ContinuousOn (tailPgf f m) (Set.Icc (0 : ℝ) 1) :=
    pgf_cont (fun k => hf.1 _) ((summable_nat_add_iff m).mpr hf.2.1)
  have h := hc 0 (by simp)
  rw [ContinuousWithinAt,tail_zero] at h
  exact h.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))

theorem pgf_left_one (hf : probabilityMass f) : Tendsto (pgf f) (𝓝[<] 1) (𝓝 1) := by
  have hc := pgf_cont hf.1 hf.2.1 1 (by simp)
  rw [ContinuousWithinAt,pgf_one hf] at hc
  exact hc.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))

theorem pgf_right_zero (hf : positiveLength f) : Tendsto (pgf f) (𝓝[>] 0) (𝓝 0) := by
  have h := tail_limit hf.1 0
  rw [hf.2] at h
  exact h

theorem pgf_split (hf : probabilityMass f) (m : ℕ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    pgf f z = (∑ k ∈ range m, f k * z^k) + tailPgf f m z * z^m := by
  rw [pgf,← (pgf_sum hf hz).summable.sum_add_tsum_nat_add m,tailPgf,pgf,← tsum_mul_right]
  simp_rw [pow_add,mul_assoc]

theorem leading (hf : probabilityMass f) {m : ℕ} (hm : ∀ j < m, f j = 0)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    pgf f z = tailPgf f m z * z^m := by
  rw [pgf_split hf m hz,sum_eq_zero (fun k hk => by
    rw [hm k (mem_range.mp hk),zero_mul]),zero_add]

theorem pgf_unique (f g : Mass) (hf : probabilityMass f) (hg : probabilityMass g)
    (h : ∀ z ∈ Set.Ioo (0 : ℝ) 1, pgf f z = pgf g z) :
    f = g := by
  funext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    apply tendsto_nhds_unique_of_eventuallyEq (tail_limit hf m) (tail_limit hg m)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
    have he := h z hz
    have hzc := Set.Ioo_subset_Icc_self hz
    have same : ∑ i ∈ range m, f i * z^i = ∑ i ∈ range m, g i * z^i :=
      sum_congr rfl fun i hi => by rw [ih i (mem_range.mp hi)]
    rw [pgf_split hf m hzc,pgf_split hg m hzc,same] at he
    exact mul_right_cancel₀ (pow_pos hz.1 m).ne' (add_left_cancel he)

end OrientedBlocks
