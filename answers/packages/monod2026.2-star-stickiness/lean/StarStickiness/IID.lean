module

public import StarStickiness.ZeroSlope
public import StarStickiness.Essential

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

open MeasureTheory ProbabilityTheory

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (law : Measure Y)
  (data : ℕ → Ω → Y) (hm : ∀ i, MeasurePreserving (data i) μ law)
  (hind : iIndepFun data μ)

include hm hind

omit [IsProbabilityMeasure μ] in
theorem iid_average (f : Y → ℝ) (hf : Measurable f) (hi' : Integrable f law) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ => (∑ i ∈ range m, f (data i ω)) / (m : ℝ))
      atTop (𝓝 (∫ y, f y ∂law)) := by
  have hid (i : ℕ) : IdentDistrib (data i) (data 0) μ μ :=
    ⟨(hm i).measurable.aemeasurable,(hm 0).measurable.aemeasurable,
      (hm i).map_eq.trans (hm 0).map_eq.symm⟩
  have he := strong_law_ae_real (fun i => f ∘ data i)
    ((hm 0).integrable_comp_of_integrable hi')
    (fun _ _ hij => (hind.indepFun hij).comp hf hf)
    (fun i => (hid i).comp hf)
  have hh : (∫ ω, f (data 0 ω) ∂μ) = ∫ y, f y ∂law := by
    rw [← integral_map (hm 0).measurable.aemeasurable hf.aestronglyMeasurable,(hm 0).map_eq]
  simpa only [Function.comp_apply,hh] using he

omit [IsProbabilityMeasure μ] in
theorem iid_positive (f : Y → ℝ) (hf : Measurable f) (hi' : Integrable f law)
    (hp : 0 < ∫ y, f y ∂law) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, 0 < ∑ i ∈ range m, f (data i ω) := by
  filter_upwards [iid_average μ law data hm hind f hf hi'] with ω hω
  filter_upwards [hω.eventually_const_lt hp,eventually_gt_atTop 0] with m h hm'
  exact (div_pos_iff_of_pos_right (by positivity : 0 < (m : ℝ))).mp h

omit [IsProbabilityMeasure μ] in
theorem iid_hits [IsFiniteMeasure law] {s : Set Y} (hs : MeasurableSet s)
    (hp : 0 < law s) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, ∃ i : Fin m, data i.val ω ∈ s := by
  let f := s.indicator (1 : Y → ℝ)
  have hf : Measurable f := measurable_const.indicator hs
  have hi' : Integrable f law := (integrable_const _).indicator hs
  have hh : 0 < ∫ y, f y ∂law := by
    rw [integral_indicator_one hs,Measure.real]
    exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  filter_upwards [iid_positive μ law data hm hind f hf hi' hh] with ω hω
  filter_upwards [hω] with m h
  obtain ⟨i,hi'',he⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨⟨i,mem_range.mp hi''⟩,by_contra fun hn => he (Set.indicator_of_notMem hn _)⟩

theorem iid_sign (f : Y → ℝ) (hf : Measurable f) (hi' : Integrable f law)
    (h2 : Integrable (fun y => f y ^ 2) law) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, 0 ≤ ∑ i ∈ range m, f (data i ω)) ↔
      0 < (∫ y, f y ∂law) ∨ ∀ᵐ y ∂law, f y = 0 := by
  constructor
  · intro hp
    obtain ⟨ω,hω,havg⟩ := (hp.and (iid_average μ law data hm hind f hf hi')).exists
    have hn : 0 ≤ ∫ y, f y ∂law :=
      ge_of_tendsto havg (hω.mono fun m hm' => div_nonneg hm' (Nat.cast_nonneg _))
    rcases hn.eq_or_lt with hz|hlt
    · right
      have hid (i : ℕ) : IdentDistrib (data i) (data 0) μ μ :=
        ⟨(hm i).measurable.aemeasurable,(hm 0).measurable.aemeasurable,
          (hm i).map_eq.trans (hm 0).map_eq.symm⟩
      have hmean : (∫ ω, (f ∘ data 0) ω ∂μ) = 0 := by
        simp only [Function.comp_apply]
        rw [← integral_map (hm 0).measurable.aemeasurable hf.aestronglyMeasurable,
          (hm 0).map_eq,hz]
      have hm2 : MemLp (f ∘ data 0) 2 μ := by
        rw [memLp_two_iff_integrable_sq (hf.comp (hm 0).measurable).aestronglyMeasurable]
        exact (hm 0).integrable_comp_of_integrable h2
      have hx := iid_centered μ _ (hind.comp (fun _ => f) (fun _ => hf))
        (fun i => (hid i).comp hf) hm2 hmean hp
      rw [← (hm 0).map_eq]
      exact (ae_map_iff (hm 0).measurable.aemeasurable
        (measurableSet_eq_fun hf measurable_const)).mpr hx
    exact Or.inl hlt
  rintro (h|h)
  · exact (iid_positive μ law data hm hind f hf hi' h).mono fun _ hw => hw.mono fun _ he => he.le
  have hæ : ∀ᵐ ω ∂μ, ∀ i, f (data i ω) = 0 :=
    ae_all_iff.mpr fun i => (hm i).quasiMeasurePreserving.ae h
  filter_upwards [hæ] with ω hω
  filter_upwards with m
  simp [hω]

end StarStickinessDraft
