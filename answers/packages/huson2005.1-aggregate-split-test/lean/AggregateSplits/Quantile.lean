module

public import AggregateSplits.Mixture
public import Mathlib.Probability.CDF

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

theorem sum_square_atomless {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f z : Ω → ℝ} (hf : Measurable f)
    (hz : MeasurePreserving z ν stdNormal) (hi : IndepFun f z ν) (t : ℝ) :
    ν {ω | f ω + (z ω)^2 = t} = 0 := by
  let A := {p : ℝ × ℝ | p.1 + p.2 ^ 2 = t}
  have mA : MeasurableSet A := measurableSet_eq_fun (by fun_prop) measurable_const
  change ν ((fun ω => (f ω, z ω)) ⁻¹' A) = 0
  rw [← Measure.map_apply (hf.prodMk hz.measurable) mA,
    hi.map_prod_eq_prod_map_map hf.aemeasurable hz.measurable.aemeasurable,
    hz.map_eq, Measure.prod_apply mA]
  suffices h : ∀ x : ℝ, stdNormal (Prod.mk x ⁻¹' A) = 0 by simp_rw [h, lintegral_zero]
  intro x
  by_cases he : ∃ y : ℝ, x + y^2 = t
  · obtain ⟨y, hy⟩ := he
    refine measure_mono_null ?_ (measure_union_null (measure_singleton y) (measure_singleton (-y)))
    intro u hu
    change x + u^2 = t at hu
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : u^2 = y^2)
  · have h : Prod.mk x ⁻¹' A = ∅ := Set.eq_empty_of_forall_notMem fun y hy => he ⟨y,hy⟩
    rw [h, measure_empty]

instance square_continuous (q : ℕ) : NullSingletonClass (chiSquare (q+1)) := by
  constructor
  intro t
  let E := Fin (q+1)
  let a : E := ⟨0, Nat.succ_pos q⟩
  let T := univ.erase a
  let S := ({a} : Finset E)
  let f := fun z : E → ℝ => ∑ i ∈ T, (z i)^2
  have hd : Disjoint T S := disjoint_left.mpr fun i hi hs => (mem_erase.mp hi).1 (mem_singleton.mp hs)
  have hi : IndepFun f (fun z => z a) (gaussianScores E) := by
    have h := ((iid E).indepFun_finset T S hd (fun i => (coord i).measurable)).comp
      (φ := fun y : T → ℝ => ∑ i, (y i)^2) (ψ := fun y : S → ℝ => y ⟨a, mem_singleton_self a⟩)
      (by fun_prop) (show Measurable (fun y : S → ℝ => y ⟨a,mem_singleton_self a⟩) by fun_prop)
    have h' : f = (fun y : T → ℝ => ∑ i, (y i)^2) ∘ (fun (z : E → ℝ) i => z i.val) := by
      ext z
      exact (sum_coe_sort T fun i => (z i)^2).symm
    rw [h']
    exact h
  have he : (fun z : E → ℝ => ∑ i, (z i)^2) = (fun z => f z + (z a)^2) :=
    funext fun z => (sum_erase_add _ (fun i => (z i)^2) (mem_univ a)).symm
  rw [chiSquare, Measure.map_apply (by fun_prop) (measurableSet_singleton t), he]
  exact sum_square_atomless (by unfold f; fun_prop) (coord a) hi t

theorem square_tail (q : ℕ) :
    ContinuousOn (fun x => prob (chiSquare q) (Set.Ioi x)) (Set.Ici 0) ∧
    prob (chiSquare q) (Set.Ioi 0) = if q = 0 then 0 else 1 := by
  cases q with
  | zero =>
    have ht (x : ℝ) (hx : 0 ≤ x) : prob (chiSquare 0) (Set.Ioi x) = 0 := by
      rw [prob, chiSquare, Measure.map_apply (by fun_prop) measurableSet_Ioi]
      have he : (fun z : Fin 0 → ℝ => ∑ i, (z i)^2) ⁻¹' Set.Ioi x = ∅ := by
        ext z
        simp [hx]
      rw [he, measure_empty, ENNReal.toReal_zero]
    exact ⟨continuousOn_const.congr ht, ht _ le_rfl⟩
  | succ q =>
    constructor
    · have h : IntegrableOn (fun _ => (1:ℝ)) (Set.Ioi (0:ℝ)) (chiSquare (q+1)) := integrableOn_const
      simpa only [prob, measureReal_def, setIntegral_const, smul_eq_mul, mul_one] using h.continuousOn_Ici_primitive_Ioi
    · have hn : chiSquare (q+1) (Set.Iio 0) = 0 := by
        rw [chiSquare, Measure.map_apply (by fun_prop) measurableSet_Iio]
        refine measure_mono_null ?_ (measure_empty (μ := gaussianScores (Fin (q+1))))
        intro z hz
        exact (not_lt_of_ge (sum_nonneg (s := univ) (fun i _ => sq_nonneg (z i))) hz).elim
      have h : chiSquare (q+1) (Set.Iic 0) = 0 := by
        rw [← Set.Iio_union_right]
        exact measure_union_null hn (measure_singleton _)
      rw [ite_eq_right (Nat.succ_ne_zero q), prob, ← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
        h, tsub_zero, ENNReal.toReal_one]

theorem positive_tail (q : ℕ) :
    ContinuousOn (fun x => prob (positiveSquareLaw q) (Set.Ioi x)) (Set.Ici 0) ∧
    prob (positiveSquareLaw q) (Set.Ioi 0) = 1 - 1 / 2^q := by
  constructor
  · simp_rw [gaussian_mixture q _ measurableSet_Ioi]
    exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (square_tail i).1
  · have he (j : ℕ) : prob (chiSquare j) Set.univ = 1 := probReal_univ
    have hu : prob (positiveSquareLaw q) Set.univ = 1 := probReal_univ
    rw [gaussian_mixture _ _ MeasurableSet.univ] at hu
    simp_rw [he, mul_one] at hu
    rw [gaussian_mixture _ _ measurableSet_Ioi]
    conv_rhs => lhs; rw [← hu]
    rw [← sum_erase_add _ (fun j => (q.choose j : ℝ) / 2^q) (mem_range.mpr (Nat.succ_pos q))]
    rw [← sum_erase_add _ (fun j => (q.choose j : ℝ) / 2^q * prob (chiSquare j) (Set.Ioi 0))
      (mem_range.mpr (Nat.succ_pos q))]
    simp only [(square_tail 0).2, ite_true, mul_zero, add_zero, Nat.choose_zero_right, Nat.cast_one,
      add_sub_cancel_right]
    exact sum_congr rfl fun j hj => by
      rw [(square_tail j).2, ite_eq_right (mem_erase.mp hj).1, mul_one]

theorem tail_vanishes (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Tendsto (fun t => prob ν (Set.Ioi t)) atTop (𝓝 0) := by
  have he (t : ℝ) : prob ν (Set.Ioi t) = 1 - cdf ν t := by
    rw [cdf_eq_real]
    change ν.real _ = _
    rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  simp_rw [he]
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_cdf_atTop ν)

theorem aggregate_cut (q : ℕ) (α : ℝ) (hα : 0 < α ∧ α < 1 - 1 / 2^q) :
    ∃ t : ℝ, 0 < t ∧ prob (positiveSquareLaw q) (Set.Ioi t) = α := by
  obtain ⟨hc, h0⟩ := positive_tail q
  rw [← h0] at hα
  obtain ⟨u, hu, h⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((tail_vanishes (positiveSquareLaw q)).eventually_lt_const hα.1)).exists
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hu (hc.mono Set.Icc_subset_Ici_self)
    (show α ∈ Set.Icc _ _ from ⟨h.le, hα.2.le⟩)
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, he⟩
  rintro rfl
  exact hα.2.ne' he

end AggregateSplits
