module

public import CriticalCensus.Density

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory ProbabilityTheory

def projection {d : ℕ} (V : Channel d) (a z : Vec d) : ℝ :=
  dotProduct a (V⁻¹.mulVec z) / Real.sqrt (form V⁻¹ a)

def gaussianMeasure {d : ℕ} (V : Channel d) : Measure (Vec d) :=
  volume.withDensity (fun z => ENNReal.ofReal (density V z))

theorem gaussian_ratio {d : ℕ} {V : Channel d} (hV : V.PosDef) (a z : Vec d) :
    density V (z-a) = Real.exp (dotProduct a (V⁻¹.mulVec z) - form V⁻¹ a / 2) *
      density V z := by
  unfold density bell
  rw [← mul_div_assoc, ← Real.exp_add]
  congr 2
  simp only [form, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
    hV.inv.isHermitian.isSymm.dotProduct_mulVec_comm (x := z) (y := a)]
  ring

theorem gaussian_mgf {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    {a : Vec d} (ha : a ≠ 0) (t : ℝ) :
    mgf (projection V a) (gaussianMeasure V) t = Real.exp (t^2/2) := by
  let r := Real.sqrt (form V⁻¹ a)
  have hq : 0 < form V⁻¹ a := by simpa [form] using hV.inv.dotProduct_mulVec_pos ha
  have hscale : form V⁻¹ ((t / r) • a) = t^2 := by
    calc
      _ = (t / r)^2 * form V⁻¹ a := by
        simp only [form, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          sq, mul_assoc]
      _ = t^2 := by rw [div_pow, show r^2 = form V⁻¹ a from Real.sq_sqrt hq.le,
        div_mul_cancel₀ _ hq.ne']
  obtain ⟨hp, hc, _, _⟩ := density_law hd hV 0
  simp only [sub_zero] at hp
  rw [mgf, gaussianMeasure, integral_withDensity_eq_integral_toReal_smul
    hc.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ z, Real.exp (t^2/2) * density V (z - (t / r) • a) := by
      refine integral_congr_ae (.of_forall fun z => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hp z), smul_eq_mul, mul_comm (density V z),
        gaussian_ratio hV, hscale, smul_dotProduct, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
      congr 2
      unfold projection r
      ring
    _ = _ := by rw [integral_const_mul, (density_law hd hV ((t / r) • a)).2.2.2, mul_one]

end CriticalCensus
