module

public import AggregateSplits.Quantile

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

theorem cdf_center : normalCDF 0 = 1/2 := by
  have h := abs_normal (show (0:ℝ) ≤ 0 from le_rfl)
  have he : {x : ℝ | |x| ≤ 0} = {0} := by ext x; simp
  rw [he] at h
  change stdNormal.real _ = _ at h
  rw [measureReal_def, measure_singleton, ENNReal.toReal_zero] at h
  linarith

theorem cdf_properties : ContinuousOn normalCDF (Set.Ici 0) ∧ Tendsto normalCDF atTop (𝓝 1) := by
  have he (x : ℝ) : normalCDF x = 1 - stdNormal.real (Set.Ioi x) := by
    have h : normalCDF x = stdNormal.real (Set.Iic x) := rfl
    rw [h, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, sub_sub_cancel]
  constructor
  · have h : IntegrableOn (fun _ => (1:ℝ)) (Set.Ioi (0:ℝ)) stdNormal := integrableOn_const
    have hs : ContinuousOn (fun x => stdNormal.real (Set.Ioi x)) (Set.Ici 0) := by
      simpa only [setIntegral_const, smul_eq_mul, mul_one] using h.continuousOn_Ici_primitive_Ioi
    exact (continuousOn_const.sub hs).congr fun x _ => he x
  · have h : normalCDF = cdf stdNormal := funext fun x => (cdf_eq_real stdNormal x).symm
    rw [h]
    exact tendsto_cdf_atTop _

theorem width_exists (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ici 0))
    (h : Tendsto f atTop (𝓝 1)) (a : ℝ) (ha : f 0 < a ∧ a < 1) :
    ∃ x, 0 < x ∧ f x = a := by
  obtain ⟨b, hb, hx⟩ := ((eventually_ge_atTop (0:ℝ)).and (h.eventually_const_lt ha.2)).exists
  obtain ⟨x, hi, he⟩ := intermediate_value_Icc hb (hf.mono Set.Icc_subset_Ici_self)
    (show a ∈ Set.Icc _ _ from ⟨ha.1.le,hx.le⟩)
  refine ⟨x,lt_of_le_of_ne hi.1 ?_,he⟩
  rintro rfl
  exact ha.1.ne he

theorem pair_cut (q : ℕ) (α : ℝ) (hα : 0 < α ∧ α < 1 - 1 / 2^q) :
    ∃ u, 0 < u ∧ normalCDF u ^ q = 1-α := by
  refine width_exists (fun x => normalCDF x ^ q) (cdf_properties.1.pow q)
    (by simpa only [one_pow] using cdf_properties.2.pow q) _ ?_
  rw [cdf_center,div_pow,one_pow]
  constructor <;> linarith [hα.1,hα.2]

theorem confidence_cut (s : ℕ) (hs : 0 < s) (η : ℝ) (hη : 0 < η ∧ η < 1) :
    ∃ c, 0 < c ∧ (2*normalCDF c-1)^s = 1-η := by
  have h : Tendsto (fun c => (2*normalCDF c-1)^s) atTop (𝓝 1) := by
    simpa [show (2:ℝ)-1=1 by norm_num] using ((cdf_properties.2.const_mul 2).sub_const 1).pow s
  refine width_exists (fun c => (2*normalCDF c-1)^s) ((continuousOn_const.mul cdf_properties.1).sub continuousOn_const |>.pow s)
    h _ ?_
  rw [cdf_center,show (2:ℝ)*(1/2)-1 = 0 by norm_num,zero_pow hs.ne']
  constructor <;> linarith [hη.1,hη.2]

end AggregateSplits
