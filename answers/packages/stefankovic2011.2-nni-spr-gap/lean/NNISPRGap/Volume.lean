module

public import NNISPRGap.Model
public import NNISPRGap.Boxes

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

private theorem legal_cube (E : Type) :
    {a : E → ℝ | legal a} = Set.Icc (fun _ => 0) (fun _ => 3/4) := by
  ext a
  exact ⟨fun h => ⟨fun e => (h e).1, fun e => (h e).2⟩, fun h e => ⟨h.1 e, h.2 e⟩⟩

private theorem cube_volume (E : Type) [Fintype E] :
    (volume {a : E → ℝ | legal a}).toReal = (3/4 : ℝ) ^ Fintype.card E := by
  have h : (fun _ : E => (0 : ℝ)) ≤ (fun _ => 3/4) := fun _ => by norm_num
  rw [legal_cube, Real.volume_Icc_pi_toReal h]
  simp only [sub_zero, Finset.prod_const, Finset.card_univ]

theorem uniform_probability {E : Type} [Fintype E] :
    IsProbabilityMeasure (uniformJC E) ∧ ∀ᵐ a ∂(uniformJC E), legal a := by
  constructor
  · have hvol : (volume {a : E → ℝ | legal a}).toReal ≠ 0 := by
      rw [cube_volume]
      positivity
    obtain ⟨hn, ht⟩ := ENNReal.toReal_ne_zero.mp hvol
    constructor
    rw [uniformJC, smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul, ENNReal.inv_mul_cancel hn ht]
  · have hs : MeasurableSet {a : E → ℝ | legal a} := by
      rw [legal_cube]
      exact measurableSet_Icc
    exact Measure.ae_smul_measure (ae_restrict_mem hs) _

/-- **Equation 14** (`eq:budget`). Prior mass of a box for independent uniform coordinates. -/
theorem uniform_box {E : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (uniformJC E).real (box a r) = (1-r)^Fintype.card E := by
  have hs : box a r ⊆ {b : E → ℝ | legal b} := fun _ hb => (box_legal ha hr hb).1
  have hm : MeasurableSet (box a r) := measurableSet_Icc
  have hvol : (volume (box a r)).toReal = ((1-r) * (3/4)) ^ Fintype.card E := by
    have h : (fun e => r * a e) ≤ (fun e => r * a e + (1-r) * (3/4)) :=
      fun _ => le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr.2) (by norm_num))
    rw [box, Real.volume_Icc_pi_toReal h]
    simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ]
  rw [measureReal_def, uniformJC, smul_apply, Measure.restrict_apply hm,
    Set.inter_eq_left.mpr hs, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    cube_volume, hvol, mul_pow, mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]

theorem uniform_integral {E X : Type} [Fintype E] [Fintype X] {N : ℕ}
    (f : Report E X) (d : Fin N → X) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (1-r)^Fintype.card E * r^(Fintype.card E * N) * peak f d ≤
    integrated f d (uniformJC E) ∧ integrated f d (uniformJC E) ≤ peak f d := by
  obtain ⟨hprob, hlegal⟩ := uniform_probability (E := E)
  exact compare_integral f d hlegal hr fun _ ha => (uniform_box ha hr).ge

end NNISPRGap
