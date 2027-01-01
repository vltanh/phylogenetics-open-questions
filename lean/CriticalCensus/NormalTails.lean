module

public import CriticalCensus.Density
public import CriticalCensus.Envelope

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem normal_moments {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Vec d,
      Integrable (fun z => (1 + ‖z-x‖^2) * density V (z-x)) ∧
      (∫ z, (1 + ‖z-x‖^2) * density V (z-x)) ≤ C ∧
      Integrable (fun z => ‖z-x‖^4 * density V (z-x)) ∧
      (∫ z, ‖z-x‖^4 * density V (z-x)) ≤ C := by
  obtain ⟨c, hc, hbound⟩ := form_coercive hd hV.inv
  have hbell (k : ℕ) : Integrable (fun z => ‖z‖^k * bell V z) := by
    have hg := integrable_gaussian_poly hd (half_pos hc) k
    have hm : Continuous (fun z => ‖z‖^k * bell V z) := by
      unfold bell form
      fun_prop
    refine hg.mono_nonneg hm.aestronglyMeasurable
      (.of_forall fun z => mul_nonneg (pow_nonneg (norm_nonneg z) _) (Real.exp_pos _).le)
      (.of_forall fun z => mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg z) k))
    rw [bell, Real.exp_le_exp, neg_div, neg_le_neg_iff, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hbound z) zero_le_two
  have hpoly (k : ℕ) : Integrable (fun z => ‖z‖^k * density V z) := by
    simpa only [density, mul_div_assoc] using (hbell k).div_const (∫ z, bell V z)
  let f := fun z => (1 + ‖z‖^2) * density V z
  let g := fun z => ‖z‖^4 * density V z
  have hf : Integrable f := by
    simpa only [f, add_mul, pow_zero, one_mul] using (hpoly 0).fun_add (hpoly 2)
  have hg : Integrable g := hpoly 4
  refine ⟨max 1 (max (∫ z, f z) (∫ z, g z)), zero_lt_one.trans_le (le_max_left _ _),
    fun x => ⟨hf.comp_sub_right x, ?_, hg.comp_sub_right x, ?_⟩⟩
  · exact (integral_sub_right_eq_self f x).le.trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (integral_sub_right_eq_self g x).le.trans
      ((le_max_right _ _).trans (le_max_right _ _))

end CriticalCensus
