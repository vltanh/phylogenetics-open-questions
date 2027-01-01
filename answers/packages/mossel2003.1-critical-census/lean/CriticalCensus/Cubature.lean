module

public import CriticalCensus.Coordinates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem wave_integral (m : ℤ) :
    (∫ x in Set.Ico (-(1/2 : ℝ)) (1/2), wave (x * m)) = if m = 0 then 1 else 0 := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  by_cases hm : m = 0
  · subst m
    norm_num [wave, intervalIntegral.integral_const, Complex.real_smul]
  rw [ite_eq_right hm]
  let c := (m : ℂ) * (2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm)
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
  have hw (x : ℝ) : wave (x * m) = Complex.exp (c * x) := by
    unfold wave c
    congr 1
    push_cast
    ring
  have he : Complex.exp (c * ↑(1/2 : ℝ)) = Complex.exp (c * ↑(-(1/2 : ℝ))) := by
    refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨m, ?_⟩
    unfold c
    push_cast
    ring
  simp_rw [hw]
  rw [integral_exp_mul_complex hc, he, sub_self, zero_div]

theorem cube_orthogonality {d : ℕ} (k : Fin d → ℤ) :
    (∫ t in cube d, wave (dotProduct t (realPoint k))) = if k = 0 then 1 else 0 := by
  let D := Set.Ico (-(1/2 : ℝ)) (1/2)
  have hm : MeasurableSet (cube d) := by
    have e : cube d = Set.univ.pi (fun _ : Fin d => D) :=
      Set.ext fun _ => Set.mem_univ_pi.symm
    rw [e]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
  let F (i : Fin d) : ℝ → ℂ := D.indicator (fun x => wave (x * k i))
  have he (t : Vec d) : (cube d).indicator (fun s => wave (dotProduct s (realPoint k))) t =
      ∏ i, F i (t i) := by
    by_cases ht : t ∈ cube d
    · rw [Set.indicator_of_mem ht]
      have hp (i : Fin d) : F i (t i) = wave (t i * k i) := Set.indicator_of_mem (ht i) _
      simp only [hp, wave, dotProduct, realPoint, Finset.mul_sum, Complex.ofReal_sum,
        Finset.sum_mul, Complex.exp_sum]
    · rw [Set.indicator_of_notMem ht]
      have hn : ¬ ∀ i, t i ∈ D := ht
      obtain ⟨i, hi⟩ := not_forall.mp hn
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [← integral_indicator hm]
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ) F]
  have hi (i : Fin d) : (∫ x, F i x) = if k i = 0 then 1 else 0 := by
    unfold F D
    rw [integral_indicator measurableSet_Ico, wave_integral]
  by_cases hk : k = 0
  · subst k
    simp [hi]
  · rw [ite_eq_right hk]
    obtain ⟨i, hi'⟩ := Function.ne_iff.mp hk
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((hi i).trans (ite_eq_right hi'))

end CriticalCensus
