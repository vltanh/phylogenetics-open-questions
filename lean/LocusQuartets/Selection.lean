module

public import LocusQuartets.Margins

@[expose] public noncomputable section

namespace LocusQuartets

open Filter Topology MeasureTheory
open scoped Classical

variable {α ι Ω : Type*} [Finite α] [MeasurableSpace Ω]
    {μ : Measure Ω} {W : ℕ → Ω → Weights α} {G : Geometry.Topology α → Prop}

theorem measurable_scores (hm : ∀ i A C, Measurable (fun ω => W i ω A C))
    (T : Geometry.Topology α) (m : ℕ) : Measurable (fun ω => scores W ω m T) := by
  unfold scores objective
  apply Finset.measurable_fun_sum
  intro f _
  by_cases h : f.Shows T
  · simp only [ite_eq_left h,Frame.weight,average]
    exact (Finset.measurable_fun_sum _ fun i _ => hm i _ _).div_const _
  · simp only [ite_eq_right h]
    exact measurable_const

theorem measurable_wins (hm : ∀ i A C, Measurable (fun ω => W i ω A C))
    (m : ℕ) : MeasurableSet {ω | Wins G (scores W ω m)} := by
  unfold Wins Optimal
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro T
  by_cases h : G T
  · simp [h]
  · simp only [h,imp_false]
    change MeasurableSet {ω | ∀ U, scores W ω m U ≤ scores W ω m T}ᶜ
    rw [Set.ofPred_forall]
    exact (MeasurableSet.iInter fun U =>
      measurableSet_le (measurable_scores hm U m) (measurable_scores hm T m)).compl

namespace Rates

variable {p : Rates} {agg : Bool} {e : Pairs ι α} {B T : Geometry.Topology α}
    {t : ℝ}

/-- On a single probability-one event every aggregate comparison converges
to the corresponding population margin. -/
theorem Observations.limits [IsProbabilityMeasure μ] (ht : 0 < t) (ho : p.Observations agg e B t μ W) (hk : e.Keeps T)
    (hs : p.load t ≤ 1/32) :
    ∃ d, ∀ᵐ ω ∂μ, ∀ U, Tendsto (fun m => scores W ω m T - scores W ω m U)
      atTop (𝓝 (2 * p.margin agg e B t d T U)) := by
  choose! d hd using ho.2
  have all : ∀ᵐ ω ∂μ, ∀ f : Frame α, e.Faces f →
      Tendsto (sampleMean (difference W f) ω) atTop
        (𝓝 (p.contrast t agg (e.view B f) (d f))) := by
    apply eventually_all.mpr
    intro f
    by_cases hf : e.Faces f
    · exact (p.sample_limit agg (e.view B f) (d f) ht hs (hd f hf)).mono fun _ ha _ => ha
    · exact Eventually.of_forall fun _ h => (hf h).elim
  refine ⟨d, ?_⟩
  filter_upwards [all] with ω hω
  intro U
  simp only [scores_sub,margin]
  exact (tendsto_finsetSum (disagreements T U) fun f hf =>
    hω f (hk.faces (mem_disagreements.mp hf).1)).const_mul 2

theorem Criterion.success (ht : 0 < t) (hc : p.Criterion agg e B T G) (hs : p.load t ≤ 1/32)
    (hp : ∀ U, ¬ G U → ∀ d, 0 < p.margin agg e B t d T U)
    (ho : p.Observations agg e B t μ W) [IsProbabilityMeasure μ] :
    Selects μ W G := by
  obtain ⟨d,hd⟩ := ho.limits ht hc.1 hs
  suffices h : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, Wins G (scores W ω m) from
    ⟨h, probability_limit (measurable_wins ho.1) h⟩
  filter_upwards [hd] with ω hω
  apply eventually_all.mpr
  intro U
  by_cases h : G U
  · exact Eventually.of_forall fun _ _ => h
  have pos := mul_pos (by norm_num : (0:ℝ) < 2) (hp U h d)
  filter_upwards [(tendsto_order.mp (hω U)).1 0 pos] with m hm
  intro hmax
  exact ((not_lt.mpr (hmax T)) (sub_pos.mp hm)).elim

/-- The neighborhood depends on the species design and rates. It is
uniform over all continuation laws and joint observational distributions. -/
theorem Criterion.selection (hc : p.Criterion agg e B T G) :
    ∀ᶠ t in 𝓝[>] 0, ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : ℕ → Ω → Weights α), p.Observations agg e B t μ W → Selects μ W G := by
  filter_upwards [time_pos,hc.common_window,p.load_small] with t ht hp hs
  intro μ _ W ho
  exact hc.success ht hs hp ho

end Rates

end LocusQuartets
