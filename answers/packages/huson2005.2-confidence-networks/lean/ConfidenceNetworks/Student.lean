module

public import ConfidenceNetworks.Cdf
public import ConfidenceNetworks.Blocks

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

variable {r : ℕ}

theorem length_measurable : Measurable (lengthScale (r := r)) :=
  (Finset.measurable_sum _ fun d _ => (measurable_pi_apply d).pow_const (2 : ℕ)).sqrt

theorem pivot_measurable : Measurable (pivot (r := r)) := by
  unfold pivot
  exact (continuous_abs.measurable.comp
    (measurable_pi_apply (X := fun _ : Fin (r+1) => ℝ) 0)).div length_measurable

theorem pivot_nonneg (x : Fin (r+1) → ℝ) : 0 ≤ pivot x :=
  div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

theorem pivot_scale (x : Fin (r+1) → ℝ) {a : ℝ} (ha : 0 < a) :
    pivot (fun i => x i / a) = pivot x := by
  have he : lengthScale (fun i => x i / a) = lengthScale x / a := by
    simp only [lengthScale, div_pow, ← sum_div]
    rw [Real.sqrt_div (sum_nonneg fun i _ => sq_nonneg _), Real.sqrt_sq ha.le]
  unfold pivot
  rw [he, abs_div, abs_of_pos ha, div_div_div_cancel_right₀ ha.ne']

theorem reference_no_atom (i : Fin (r+1)) (t : ℝ) : reference r {x | x i = t} = 0 :=
  normal_atomless (measurable_pi_apply i)
    (measurePreserving_eval (fun _ : Fin (r+1) => gaussianReal 0 1) i).map_eq t

theorem length_zero (hr : 0 < r) : reference r {x | lengthScale x = 0} = 0 := by
  let i : Fin (r+1) := ⟨1, by omega⟩
  refine measure_mono_null ?_ (reference_no_atom i 0)
  intro x hx
  by_contra h
  have hp : 0 < lengthScale x :=
    Real.sqrt_pos.mpr (sum_pos' (fun j _ => sq_nonneg (x j))
      ⟨i, by simp [peers, i], sq_pos_of_ne_zero h⟩)
  exact hp.ne' hx

theorem reference_independent :
    IndepFun (fun x : Fin (r+1) → ℝ => |x 0|) lengthScale (reference r) := by
  have h : iIndepFun (fun d (x : Fin (r+1) → ℝ) => (x d)^2) (reference r) :=
    iIndepFun_pi (X := fun _ x => x^2) fun _ => by fun_prop
  have hm (d : Fin (r+1)) : Measurable (fun x : Fin (r+1) → ℝ => (x d)^2) := by fun_prop
  have he := (h.indepFun_finsetSum_of_notMem hm (s := peers (r+1)) (i := 0)
    (by simp [peers])).symm.comp Real.continuous_sqrt.measurable Real.continuous_sqrt.measurable
  unfold lengthScale
  simpa only [Function.comp_def, Finset.sum_apply, Real.sqrt_sq_eq_abs] using he

theorem student_atomless (hr : 0 < r) (t : ℝ) : student r {t} = 0 := by
  let f := fun x : Fin (r+1) → ℝ => |x 0|
  let E := {u : ℝ × ℝ | u.1 = t * u.2}
  have me : MeasurableSet E := measurableSet_eq_fun measurable_fst (measurable_const.mul measurable_snd)
  have mf : Measurable f := continuous_abs.measurable.comp (measurable_pi_apply _)
  have he (d : ℝ) : ((reference r).map f) ((fun x => (x,d)) ⁻¹' E) = 0 := by
    rw [Measure.map_apply mf (measurable_prodMk_right me)]
    exact absolute_atomless (reference_no_atom 0) (t*d)
  have heq : reference r {x | f x = t * lengthScale x} = 0 := by
    change reference r ((fun x => (f x, lengthScale x)) ⁻¹' E) = 0
    rw [← Measure.map_apply (mf.prodMk length_measurable) me,
      reference_independent.map_prod_eq_prod_map_map mf.aemeasurable length_measurable.aemeasurable,
      Measure.prod_apply_symm me]
    simp [he]
  rw [student, Measure.map_apply pivot_measurable (measurableSet_singleton _)]
  refine measure_mono_null ?_ (measure_union_null (length_zero hr) heq)
  intro x hx
  by_cases h : lengthScale x = 0
  · exact Or.inl h
  · exact Or.inr ((div_eq_iff h).mp hx)

theorem pivot_reference {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : Ω → Fin (r+1) → ℝ} (mx : Measurable x) (hi : iIndepFun (fun d ω => x ω d) μ)
    {a : ℝ} (ha : 0 < a)
    (hn : ∀ d, μ.map (fun ω => x ω d / a) = gaussianReal 0 1) :
    μ.map (fun ω => pivot (x ω)) = student r := by
  have m (d) := (measurable_pi_iff.mp mx d).div_const a
  have h1 : iIndepFun (fun d ω => x ω d / a) μ :=
    hi.comp (fun _ t => t / a) fun _ => by fun_prop
  have h2 : (μ.map fun ω d => x ω d / a) = reference r :=
    (h1.map_fun_eq_pi_map fun d => (m d).aemeasurable).trans (congrArg Measure.pi (funext hn))
  rw [student, ← h2, Measure.map_map pivot_measurable (measurable_pi_iff.mpr m)]
  simp only [Function.comp_def, pivot_scale _ ha]

end ConfidenceNetworks
