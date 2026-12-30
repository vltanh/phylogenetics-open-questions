module

public import LocusQuartets.Population
public import LocusQuartets.Conjecture

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets

open MeasureTheory Filter Topology

namespace Rates

variable {α ι Ω : Type*} [Finite α] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℕ → Ω → Weights α}
    {p : Rates} {agg : Bool} {e : Pairs ι α} {B T : Geometry.Topology α} {t : ℝ}

/-- The expected objective gap is twice the sum of the projected
contrasts over ordered frames witnessing a disagreement. -/
theorem Observations.population_sub (ho : p.Observations agg e B t μ W)
    (ht : 0 < t) (hs : p.load t ≤ 1/32) (hk : e.Keeps T)
    (hi : IntegrableWeights μ (W 0)) :
    ∃ d, ∀ U, population μ (W 0) T - population μ (W 0) U = 2 * p.margin agg e B t d T U := by
  choose! d hd using ho.2
  refine ⟨d,fun U => ?_⟩
  rw [hi.population_sub,margin]
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  have h := hd f (hk.faces (mem_disagreements.mp hf).1)
  rw [hi.contrast,← p.integral agg (e.view B f) (d f) ht hs,
    ← p.sample_map agg (e.view B f) (d f) ht h 0,
    integral_map (h.1 0).aemeasurable measurable_id.aestronglyMeasurable]
  rfl

/-- The population comparison uses the common neighborhood for all
continuation laws. It does not require a choice of coupling of quartets. -/
theorem Criterion.population_unique
    (hc : p.Criterion agg e B T (fun U => U = T)) (ht : 0 < t) (hs : p.load t ≤ 1/32)
    (hp : ∀ U, U ≠ T → ∀ d, 0 < p.margin agg e B t d T U)
    (ho : p.Observations agg e B t μ W) (hcopies : CopyBound μ (W 0) (p.load t)) :
    (∀ U, Integrable (fun ω => objective (W 0 ω) U) μ) ∧
    (∀ U, Optimal (population μ (W 0)) U ↔ U = T) := by
  have hi := hcopies.integrable (p.load_pos ht).le (ho.1 0)
  obtain ⟨d,hd⟩ := ho.population_sub ht hs hc.1 hi
  refine ⟨hi.objective_integrable,optimal_iff_of_strict ?_⟩
  intro U hn
  rw [← sub_pos,hd]
  exact mul_pos (by norm_num) (hp U hn d)

theorem Criterion.population_selection
    (hc : p.Criterion agg e B T (fun U => U = T)) :
    ∀ᶠ t in 𝓝[>] 0, ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (W : ℕ → Ω → Weights α),
      p.Observations agg e B t μ W → CopyBound μ (W 0) (p.load t) →
      (∀ U, Integrable (fun ω => objective (W 0 ω) U) μ) ∧
      (∀ U, Optimal (population μ (W 0)) U ↔ U = T) ∧ Selects μ W (fun U => U = T) := by
  filter_upwards [time_pos,p.load_small,hc.common_window] with t ht hs hp
  intro Ω _ μ _ W ho hw
  obtain ⟨hi,h⟩ := hc.population_unique ht hs hp ho hw
  exact ⟨hi,h,hc.success ht hs hp ho⟩

end Rates

namespace Six

variable (p : Rates) (agg : Bool) {B T : Tree}

theorem population_low (ht : FalseTree T) (h : p.u < p.threshold agg) :
    PopulationPredicts p agg B T :=
  (p.false_criterion agg h ht.1 (false_preference ht)).population_selection

theorem population_high (hb : TrueTree B) (h : p.threshold agg < p.u) :
    PopulationPredicts p agg B B :=
  (p.true_criterion agg h hb.1).population_selection

/-- With the upper duration 2t³, the grouped topology is the unique
maximizer both in expectation and eventually in independent samples. -/
theorem population_counterexample (h : p.u = 0) :
    ∃ B T : Tree, TrueTree B ∧ FalseTree T ∧ T ≠ B ∧ ∀ r, PopulationPredicts p r B T := by
  obtain ⟨B,T,hb,ht⟩ := exists_trees
  exact ⟨B,T,hb,ht,distinct_trees hb ht,fun r =>
    population_low p r ht (h ▸ p.threshold_pos r)⟩

end Six
end LocusQuartets
