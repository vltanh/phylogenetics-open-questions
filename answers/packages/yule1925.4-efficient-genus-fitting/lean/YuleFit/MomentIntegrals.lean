module
public import YuleFit.Moments
public import YuleFit.Derivatives
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval Topology
open Filter MeasureTheory

lemma singleton_integral (a θ : ℝ) (ha : 0<a) (hθ : 0<θ) :
    singleton a θ=1-(∫ u in a..1,u^θ) := by
  rw [integral_rpow (Or.inl (by linarith : -1<θ))]
  simp only [Real.one_rpow]
  unfold singleton
  field_simp <;> ring

lemma mean_integral (a θ : ℝ) (ha : 0<a) (hb : a<1) :
    meanSize a θ=1+(∫ u in a..1,u^(θ-2)) := by
  unfold meanSize
  by_cases eq : θ=1
  · rw [eq,if_pos rfl]
    norm_num only [show (1:ℝ)-2 = -1 by norm_num,Real.rpow_neg_one]
    rw [integral_inv_of_pos ha zero_lt_one]
    simp [ha.ne',sub_eq_add_neg]
  · rw [if_neg eq,integral_rpow (Or.inr ⟨by intro h; apply eq; linarith,?_⟩)]
    · simp only [show θ-2+1=θ-1 by ring,Real.one_rpow]
      field_simp <;> ring
    · rw [Set.uIcc_of_le hb.le]
      intro h
      linarith [h.1]

lemma rpow_integral_cutoff_gradient (a r : ℝ) (ha : 0<a) (hb : a<1) :
    HasDerivAt (fun z => ∫ u in z..1,u^r) (-a^r) a := by
  have cont : ContinuousOn (fun u : ℝ => u^r) (Set.Ioi (0:ℝ)) := by
    intro u hu
    exact (continuousAt_id.rpow_const (Or.inl hu.ne')).continuousWithinAt
  have int : IntervalIntegrable (fun u : ℝ => u^r) volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le hb.le] using continuous_rpow_on a r ha
  exact intervalIntegral.integral_hasDerivAt_left int
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi cont a ha)
    (continuousAt_id.rpow_const (Or.inl ha.ne'))

lemma rpow_integral_shape_gradient (a r : ℝ) (ha : 0<a) (hb : a<1) :
    HasDerivAt (fun z => ∫ u in a..1,u^z) (∫ u in a..1,u^r*Real.log u) r := by
  simpa only [pow_zero,mul_one] using shape_integral_gradient a r ha hb 0

lemma singleton_cutoff_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    HasDerivAt (fun z => singleton z θ) (a^θ) a := by
  have raw := (hasDerivAt_const a (1:ℝ)).sub (rpow_integral_cutoff_gradient a θ ha hb)
  have d : HasDerivAt (fun z => 1-(∫ u in z..1,u^θ)) (a^θ) a := by
    simpa only [zero_sub,neg_neg,Pi.sub_def] using raw
  apply d.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ha hb] with z hz
  exact singleton_integral z θ hz.1 hθ

lemma mean_cutoff_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) :
    HasDerivAt (fun z => meanSize z θ) (-a^θ/a^2) a := by
  have raw := (hasDerivAt_const a (1:ℝ)).add (rpow_integral_cutoff_gradient a (θ-2) ha hb)
  have d : HasDerivAt (fun z => 1+(∫ u in z..1,u^(θ-2))) (-a^θ/a^2) a := by
    convert raw using 1
    simp only [zero_add,Real.rpow_sub ha,Real.rpow_two]
    ring
  apply d.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ha hb] with z hz
  exact mean_integral z θ hz.1 hz.2

lemma singleton_shape_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    HasDerivAt (singleton a) (∫ u in a..1,weight θ u) θ := by
  have raw := (hasDerivAt_const θ (1:ℝ)).sub (rpow_integral_shape_gradient a θ ha hb)
  have value : -(∫ u in a..1,u^θ*Real.log u)=(∫ u in a..1,weight θ u) := by
    simp only [weight,neg_mul,intervalIntegral.integral_neg]
  have d : HasDerivAt (fun z => 1-(∫ u in a..1,u^z)) (∫ u in a..1,weight θ u) θ := by
    simpa only [zero_sub,value,Pi.sub_def] using raw
  apply d.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hθ] with z hz
  exact singleton_integral a z ha hz

lemma mean_shape_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) :
    HasDerivAt (meanSize a) (∫ u in a..1,u^(θ-2)*Real.log u) θ := by
  have integral := (rpow_integral_shape_gradient a (θ-2) ha hb).comp θ ((hasDerivAt_id θ).sub_const 2)
  have d : HasDerivAt (fun z => 1+(∫ u in a..1,u^(z-2)))
      (∫ u in a..1,u^(θ-2)*Real.log u) θ := by
    simpa only [Function.comp_def,sub_zero,zero_add,mul_one,Pi.add_def,id_eq] using
      (hasDerivAt_const θ (1:ℝ)).add integral
  exact d.congr_of_eventuallyEq (Eventually.of_forall fun z => mean_integral a z ha hb)

end YuleFit
