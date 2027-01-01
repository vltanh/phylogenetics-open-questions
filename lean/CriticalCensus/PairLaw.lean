module

public import CriticalCensus.Projection
public import CriticalCensus.Crossing
public import CriticalCensus.Duality

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory ProbabilityTheory

private def Φ (t : ℝ) := (gaussianReal 0 1).real (Set.Iic t)

private theorem cdf (t : ℝ) :
    (∫ z : ℝ in Set.Iic t, Real.exp (-(z^2)/2) / Real.sqrt (2 * Real.pi)) = Φ t := by
  rw [Φ, Measure.real_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun z => by simp [gaussianPDFReal]; positivity)]
  simp [gaussianPDFReal, div_eq_mul_inv, mul_comm]

private theorem cdf_symmetry (t : ℝ) : Φ (-t) = 1 - Φ t := by
  have he : (fun z : ℝ => -z) ⁻¹' Set.Iic (-t) = Set.Ici t := by
    ext
    simp
  have hm := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at hm
  unfold Φ
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [← hm, Measure.real_def, Measure.map_apply (show Measurable (fun x : ℝ => -x) by fun_prop) measurableSet_Iic,
    he, ← Measure.real_def, ← measureReal_congr Ioi_ae_eq_Ici, ← Set.compl_Iic,
    measureReal_compl measurableSet_Iic, hm, probReal_univ]

private theorem prob_lt {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    {a : Vec d} (ha : a ≠ 0) (t : ℝ) :
    (∫ z, (if projection V a z ≤ t then (1:ℝ) else 0) * density V z) = Φ t := by
  have hm : Measurable (projection V a) := by
    unfold projection
    fun_prop
  have hs := hm (measurableSet_Iic (a := t))
  have hp := density_law hd hV 0
  simp only [sub_zero] at hp
  rw [Φ, ← projection_law hd hV ha, Measure.real_def, Measure.map_apply hm measurableSet_Iic,
    gaussianMeasure, withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal
      hp.2.2.1.integrableOn (Filter.Eventually.of_forall hp.1), ENNReal.toReal_ofReal
        (integral_nonneg hp.1), ← integral_indicator hs]
  simp [Set.indicator, ite_mul]

private theorem crossing_value {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    (x y : Vec d) :
    average V (crossing V x y) y - average V (crossing V x y) x =
      2 * Φ (Real.sqrt (form V⁻¹ (x-y)) / 2) - 1 := by
  by_cases hxy : x = y
  · subst y
    have h := cdf_symmetry 0
    rw [neg_zero] at h
    simp [form]
    linarith
  have ha := sub_ne_zero.mpr hxy
  let r := Real.sqrt (form V⁻¹ (x-y))
  have hr : 0 < form V⁻¹ (x-y) := by
    simpa [form] using hV.inv.dotProduct_mulVec_pos ha
  have hp : 0 < r := Real.sqrt_pos.mpr hr
  have hpr (z : Vec d) : projection V (x-y) (z+x-y) = projection V (x-y) z + r := by
    rw [add_sub_assoc, projection, projection, Matrix.mulVec_add, dotProduct_add, add_div]
    congr 1
    exact (div_eq_iff hp.ne').mpr (by
      change form V⁻¹ (x-y) = r * r
      rw [← sq, Real.sq_sqrt hr.le])
  have hy : average V (crossing V x y) y = Φ (r/2) := by
    rw [average, ← integral_add_right_eq_self (fun z => crossing V x y z * density V (z-y)) y,
      ← prob_lt hd hV ha]
    simp only [crossing, add_sub_cancel_right, r]
  have hx : average V (crossing V x y) x = Φ (-(r/2)) := by
    rw [average, ← integral_add_right_eq_self (fun z => crossing V x y z * density V (z-x)) x,
      ← prob_lt hd hV ha]
    simp only [crossing, add_sub_cancel_right, hpr]
    have hi (s : ℝ) : s + r ≤ r / 2 ↔ s ≤ -(r / 2) := by constructor <;> intro <;> linarith
    simp only [← show r = Real.sqrt (form V⁻¹ (x-y)) from rfl, hi]
  rw [hy, hx, cdf_symmetry]
  change Φ (r/2) - _ = 2 * Φ (r/2) - 1
  ring


theorem gaussian_pair {d H n : ℕ} {B W : Channel d} (hd : 0 < d) (hH : 0 < H)
    (hs : W.transpose = W) (ho : observed B W H) (hn : H ≤ n) (x y : Vec d) :
    (∀ f, box f → Measurable f →
      |transition B W n f x - transition B W n f y| ≤ PairProfile B W n x y) ∧
    ∃ f, box f ∧ Measurable f ∧ PairProfile B W n x y ≤
      |transition B W n f x - transition B W n f y| := by
  have hV := gramian_posDef hs ho hn
  let a := (B ^ n).transpose.mulVec x
  let b := (B ^ n).transpose.mulVec y
  let V := gramian B W n
  obtain ⟨hf, hm, hopt⟩ := crossing_optimal hd hV a b
  have hv := crossing_value hd hV a b
  have hn' : n ≠ 0 := by omega
  simp only [transition, ite_eq_right hn', PairProfile, Matrix.mulVec_sub, cdf]
  rw [← hv]
  exact ⟨hopt, crossing V a b, hf, hm, by rw [abs_sub_comm]; exact le_abs_self _⟩

end CriticalCensus
