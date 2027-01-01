module

public import NNISPRGap.Budget
public import NNISPRGap.Volume

@[expose] public noncomputable section

namespace NNISPRGap

private theorem peak_nonneg {E X : Type} [Fintype E] [Fintype X] {N : ℕ}
    (f : Report E X) (d : Fin N → X) : 0 ≤ peak f d := by
  obtain ⟨a, ha, hmax⟩ := (profile_max f d).1
  exact (likelihood_range f d ha).1.trans_eq hmax

theorem profile_covered {E X : Type} [Fintype E] [Fintype X] {n N : ℕ} (q : Scale n)
    (f : Report E X) (d : Fin N → X) :
    covered q f d (peak f d) := by
  have hg : 0 ≤ gap q N := by
    unfold gap
    exact div_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) q.spos.le) (scale_bounds q).2.1.le)
      (by norm_num)
  exact ⟨mul_le_of_le_one_left (peak_nonneg f d)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hg)), le_rfl⟩

private theorem box_width {x : ℝ} (hx : 0 < x) :
    Real.exp (-Real.log (x + 1)) ≤ 1 - Real.exp (-(1 / x)) := by
  rw [Real.exp_neg, Real.exp_log (by positivity), le_sub_comm, Real.exp_neg]
  calc
    _ ≤ (1 / x + 1)⁻¹ :=
      (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr (Real.add_one_le_exp _)
    _ = _ := by field_simp; ring

/-- **Equation 14** (`eq:budget`). Explicit integrated-weight coverage for independent uniform JC coordinates. -/
theorem uniform_covered {E X : Type} [Fintype E] [Fintype X] {n N : ℕ} (q : Scale n)
    (h : q.s = Real.exp (-q.L)) (hm : Fintype.card E ≤ 2*n) (hN : abundant q N)
    (f : Report E X) (d : Fin N → X) :
    covered q f d (integrated f d (uniformJC E)) := by
  have hpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (enough q hN).1
  let r := Real.exp (-(1 / (N : ℝ)))
  have hr : r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  obtain ⟨hlo, hhi⟩ := uniform_integral f d hr
  refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (peak_nonneg f d)) hlo, hhi⟩
  calc
    _ ≤ Real.exp (-((Fintype.card E : ℝ) * (1 + Real.log ((N : ℝ) + 1)))) :=
      Real.exp_le_exp.mpr (neg_le_neg (log_budget q h hm hN))
    _ = Real.exp (-Real.log ((N : ℝ) + 1)) ^ Fintype.card E * r ^ (Fintype.card E * N) := by
      unfold r
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, Nat.cast_mul]
      congr 1
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_nonneg _) (box_width hpos) _) (pow_nonneg hr.1 _)

end NNISPRGap
