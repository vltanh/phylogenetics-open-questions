module

public import NNISPRGap.Model
public import NNISPRGap.Support
public import NNISPRGap.BasicEstimates

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

theorem eventual_abundance {n : ℕ} (q : Scale n) :
    ∀ᶠ N : ℕ in Filter.atTop, abundant q N := by
  exact (tendsto_natCast_atTop_atTop.atTop_mul_const q.spos).eventually
    (Filter.eventually_ge_atTop (100000000000 * (n:ℝ)^2))

/-- **Lemma 10** (`lem:integrate`). Uniform coverage of all data at fixed scale by a full-support prior. -/
theorem eventual_integral {E X : Type} [Fintype E] [Fintype X] {n : ℕ} (q : Scale n)
    (hm : Fintype.card E ≤ 2*n) {μ : Measure (E → ℝ)} (hμ : prior μ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (f : Report E X) (d : Fin N → X),
      covered q f d (integrated f d μ) := by
  obtain ⟨hprob, hlegal, hfull⟩ := hμ
  have hn : 0 < (n:ℝ) := zero_lt_one.trans_le (scale_bounds q).1
  have hs := q.spos
  have hL := (scale_bounds q).2.1
  let r := Real.exp (-(q.s*q.L/(32*n)))
  have hr : r ∈ Set.Ico (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))⟩
  obtain ⟨v, hv, hbox⟩ := interior_boxes hfull hr
  have hlog : ∀ᶠ N : ℕ in Filter.atTop, -((N:ℝ)*q.s*q.L/16) ≤ Real.log v := by
    have htop : Filter.Tendsto (fun N : ℕ => (N:ℝ)*q.s*q.L) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const hs).atTop_mul_const hL
    refine (htop.eventually (Filter.eventually_ge_atTop (-16 * Real.log v))).mono fun N hN => ?_
    linarith only [hN]
  refine hlog.mono fun N hN f d => ?_
  obtain ⟨hlo, hhi⟩ := compare_integral f d hlegal (Set.Ico_subset_Icc_self hr) hbox
  have hrpow : Real.exp (-((N:ℝ)*q.s*q.L/16)) ≤ r^(Fintype.card E * N) := by
    have hm' : (Fintype.card E:ℝ) ≤ 2 * (n:ℝ) := by exact_mod_cast hm
    unfold r
    rw [← Real.exp_natCast_mul, Real.exp_le_exp, Nat.cast_mul]
    calc
      _ = 2 * (n:ℝ) * N * (-(q.s*q.L/(32*n))) := by
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonpos_right
        (mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg _)) (neg_nonpos.mpr (by positivity))
  have hfactor : Real.exp (-gap q N) ≤ v * r^(Fintype.card E * N) := by
    have hgap : -gap q N = -((N:ℝ)*q.s*q.L/16) + -((N:ℝ)*q.s*q.L/16) := by
      unfold gap
      ring
    rw [hgap, Real.exp_add]
    exact mul_le_mul ((Real.le_log_iff_exp_le hv).mp hN) hrpow (Real.exp_nonneg _) hv.le
  have hpeak : 0 ≤ peak f d := by
    obtain ⟨a, ha, hmax⟩ := (profile_max f d).1
    rw [← hmax]
    exact (likelihood_range f d ha).1
  exact ⟨(mul_le_mul_of_nonneg_right hfactor hpeak).trans hlo, hhi⟩

end NNISPRGap
