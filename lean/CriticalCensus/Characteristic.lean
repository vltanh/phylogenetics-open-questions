module

public import CriticalCensus.Projection
public import CriticalCensus.Phases

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem gaussian_character {d : ℕ} {H : Channel d} (hd : 0 < d)
    (hH : H.PosDef) (w : Vec d) :
    (∫ t, (bell H t : ℂ) * Complex.exp ((↑(dotProduct w t) : ℂ) * Complex.I)) =
      ((∫ t, bell H t : ℝ) : ℂ) * (Real.exp (-form H w / 2) : ℂ) := by
  by_cases hw : w = 0
  · simp [hw, form, integral_complex_ofReal]
  let a := H.mulVec w
  have hinv : H⁻¹.mulVec a = w := by
    unfold a
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),
      Matrix.one_mulVec]
  have ha : a ≠ 0 := by
    intro h
    apply hw
    rw [← hinv, h, Matrix.mulVec_zero]
  have hdot (t : Vec d) : dotProduct a (H⁻¹.mulVec t) = dotProduct w t := by
    rw [hH.inv.isHermitian.isSymm.dotProduct_mulVec_comm, hinv, dotProduct_comm]
  have hq : form H⁻¹ a = form H w := hdot a
  have hf : 0 < form H w := by simpa [form] using hH.dotProduct_mulVec_pos hw
  let r := Real.sqrt (form H w)
  have hproj (t : Vec d) : r * projection H a t = dotProduct w t := by
    rw [projection, hdot, hq, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr hf)]
  have hchar : charFun ((gaussianMeasure H).map (projection H a)) r =
      (Real.exp (-form H w / 2) : ℂ) := by
    rw [projection_law hd hH ha, ProbabilityTheory.charFun_gaussianReal, Complex.ofReal_exp,
      ← Complex.ofReal_pow, show r^2 = form H w from Real.sq_sqrt hf.le]
    simp [neg_div]
  have hc : Continuous (projection H a) :=
    (continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id)).div_const _
  have hm : Continuous (fun x : ℝ => Complex.exp ((r:ℂ) * x * Complex.I)) := by fun_prop
  obtain ⟨hp, hdens, _, _⟩ := density_law hd hH 0
  simp only [sub_zero] at hp
  rw [charFun_apply_real, integral_map hc.aemeasurable hm.aestronglyMeasurable,
    gaussianMeasure, integral_withDensity_eq_integral_toReal_smul hdens.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hchar
  rw [← hchar, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hp t), Complex.real_smul, ← Complex.ofReal_mul, hproj,
    ← mul_assoc, ← Complex.ofReal_mul, density, mul_div_cancel₀ _ (bell_integral hd hH).2.ne']

end CriticalCensus
