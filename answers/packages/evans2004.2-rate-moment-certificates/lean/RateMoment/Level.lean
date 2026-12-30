module

public import RateMoment.ProbePair
public import RateMoment.Sharp

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open MeasureTheory Set Filter Topology

variable {μ ν : Measure ℝ} {d : ℕ} {M c x : ℝ}

theorem finite_laplace_continuous {cap : Option ℝ} (hμ : μ ∈ lawClass d true cap) :
    Continuous (lawLaplace μ) := by
  let := hμ.1.1
  obtain ⟨s,hs,hsμ⟩ := hμ.2.1 rfl
  have hae : ∀ᵐ y ∂μ, y ∈ hs.toFinset := by simpa using hsμ
  have hf : lawLaplace μ = fun t =>
      ∑ r ∈ hs.toFinset, (μ {r}).toReal * Real.exp (-t*r) := by
    funext t
    have hi (r : ℝ) (_ : r ∈ hs.toFinset) : Integrable (fun y => Real.exp (-t*y))
        (μ {r} • Measure.dirac r) :=
      (integrable_dirac (by finiteness)).smul_measure (measure_ne_top _ _)
    unfold lawLaplace
    conv_lhs => rw [Measure.ae_mem_finset_iff.mp hae,integral_finsetSum_measure hi]
    simp only [integral_smul_measure,integral_dirac,smul_eq_mul]
  rw [hf]
  fun_prop

theorem level_interior (hM : 1 < M) (hc : 0 < c) (hc' : c < 1) (u : ℝ) :
    ∃ x : ℝ, 0 < x ∧ x ∉ range (nodes u) ∧ Real.exp (-x) < c ∧ c < upperEnvelope M x := by
  let a := -Real.log c
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hc hc')
  have he : Real.exp (-a) = c := by rw [show -a = Real.log c by unfold a; ring, Real.exp_log hc]
  have hh := strict_lower (spike M hM.le) (by rw [spike_moment]; exact hM) ha
  rw [spike_correlation,he] at hh
  have hcont : Continuous (upperEnvelope M) := by unfold upperEnvelope; fun_prop
  have hnear : ∀ᶠ t in 𝓝 a, c < upperEnvelope M t :=
    continuousAt_const.eventually_lt hcont.continuousAt hh
  obtain ⟨δ,hδ,hne⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨x,hx,hout⟩ := (Ioo_infinite (lt_add_of_pos_right a hδ)).exists_notMem_finite
    (finite_range (nodes u))
  refine ⟨x,ha.trans hx.1,hout,(Real.exp_lt_exp.mpr (neg_lt_neg hx.1)).trans_eq he,hne ?_⟩
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hx.1)]
  linarith [hx.2]

theorem level_bracket (d : ℕ) (hM : 1 < M) (hx : 0 < x)
    (hl : Real.exp (-x) < c) (hr : c < upperEnvelope M x) :
    ∃ α ∈ lawClass d true (some M), ∃ β ∈ lawClass d true (some M),
      lawLaplace α x < c ∧ c < lawLaplace β x := by
  let y := (c + upperEnvelope M x)/2
  have hcy : c < y := by unfold y; linarith
  obtain ⟨_,_,ρ,hp,hρ,he⟩ := (positive_attainable_iff hM hx).mpr
    (show Real.exp (-x) ≤ y ∧ y < upperEnvelope M x from ⟨(hl.trans hcy).le,by unfold y; linarith⟩)
  have ha : atomic unitLaw.weight unitLaw.rate ∈ lawClass d true (some M) := by
    apply atomic_lawClass _ _ _ unit_positive
    intro B h
    rw [← Option.some.inj h,unit_moment]
    exact hM.le
  have hb : atomic ρ.weight ρ.rate ∈ lawClass d true (some M) := by
    apply atomic_lawClass _ _ _ hp
    intro B h
    rw [← Option.some.inj h]
    exact hρ
  refine ⟨_,ha,_,hb,?_,?_⟩
  · rw [lawLaplace,atomic_average _ _ (positive_supported unitLaw unit_positive)]
    exact (unit_correlation x).trans_lt hl
  · rw [lawLaplace,atomic_average _ _ (positive_supported ρ hp)]
    exact hcy.trans_eq he.symm

theorem target_mixture (hμ : μ ∈ lawClass d true (some M)) (hM : 1 < M) (hx : 0 < x)
    (hl : Real.exp (-x) < c) (hr : c < upperEnvelope M x) :
    ∃ ζ ∈ lawClass d true (some M), ∃ a ∈ Ico (0 : ℝ) 1, lawLaplace (lawMix μ ζ a) x = c := by
  obtain ⟨α,hα,β,hβ,hl',hr'⟩ := level_bracket d hM hx hl hr
  have hmid : ∃ ζ ∈ lawClass d true (some M),
      (lawLaplace μ x ≤ c ∧ c < lawLaplace ζ x) ∨
      (lawLaplace ζ x < c ∧ c ≤ lawLaplace μ x) := by
    rcases le_total (lawLaplace μ x) c with h|h
    · exact ⟨β,hβ,Or.inl ⟨h,hr'⟩⟩
    · exact ⟨α,hα,Or.inr ⟨hl',h⟩⟩
  obtain ⟨ζ,hζ,hbr⟩ := hmid
  let f := fun a => (1-a)*lawLaplace μ x + a*lawLaplace ζ x
  have hc : Continuous f := by unfold f; fun_prop
  have hmem : c ∈ f '' Icc 0 1 := by
    rcases hbr with h|h
    · apply intermediate_value_Icc (by norm_num) hc.continuousOn
      simpa [f] using And.intro h.1 h.2.le
    · apply intermediate_value_Icc' (by norm_num) hc.continuousOn
      simpa [f] using And.intro h.1.le h.2
  obtain ⟨a,ha,he⟩ := hmem
  have hne : a ≠ 1 := by
    intro he'
    have he1 : lawLaplace ζ x = c := by simpa [he',f] using he
    rcases hbr with h|h
    · exact h.2.ne' he1
    · exact h.1.ne he1
  exact ⟨ζ,hζ,a,⟨ha.1,ha.2.lt_of_ne hne⟩,(lawLaplace_mix hμ.1 hζ.1 ha hx.le).trans he⟩

end RateMoment
