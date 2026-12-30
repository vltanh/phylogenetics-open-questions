module

public import LocusQuartets.RowLaw
public import LocusQuartets.Expansion

@[expose] public noncomputable section

namespace LocusQuartets

open Filter Topology MeasureTheory ProbabilityTheory

theorem Menu.absolute_bound {k : ℕ} (d : Menu k) :
    |d.run (fun x => ‖x‖)| ≤ ((k:ℝ)+1)^4 := by
  calc
    _ ≤ ∑ r, |d.mass r * ‖r.diff‖| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r, d.mass r * ((k:ℝ)+1)^4 := by
      apply Finset.sum_le_sum
      intro r _
      rw [abs_mul,abs_of_nonneg (d.nonneg _),Real.norm_eq_abs,abs_abs]
      exact mul_le_mul_of_nonneg_left r.bound (d.nonneg _)
    _ = _ := by rw [← Finset.sum_mul, d.total,one_mul]

def sampleMean {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) :=
  (∑ i ∈ Finset.range n, X i ω) / (n:ℝ)

namespace Rates

variable (p : Rates) (agg : Bool) (v : View) (d : Continuation) {t : ℝ}

theorem integrable (ht : 0 < t) (hs : p.load t ≤ 1/32) :
    Integrable id (p.law agg v d ht) := by
  apply integrable_sum_measure (fun k => (p.part_spec agg v d ht k id).1)
  have h := (proposal_tail (p.load_pos ht).le hs (fun k => (d.later k).run (fun x => ‖x‖))
    (fun k => (d.later k).absolute_bound)).1
  apply (summable_nat_add_iff 3).mp
  simpa only [id_eq, (p.part_spec agg v d ht _ (fun x => ‖x‖)).2,stratum] using
    (summable_nat_add_iff 3).mpr h

theorem integral (ht : 0 < t) (hs : p.load t ≤ 1/32) :
    (∫ x, id x ∂p.law agg v d ht) = p.contrast t agg v d := by
  exact (integral_sum_measure (p.integrable agg v d ht hs)).trans
    (tsum_congr (fun k => (p.part_spec agg v d ht k id).2))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

theorem law_events (ht : 0 < t) {A : Set ℝ} (hA : MeasurableSet A) :
    (p.law agg v d ht).real A = p.events agg v d t A := by
  have := p.probability agg v d ht
  have hi : Integrable (A.indicator (1 : ℝ → ℝ)) (p.law agg v d ht) :=
    (integrable_const 1).indicator hA
  rw [← integral_indicator_one hA]
  exact (integral_sum_measure hi).trans
    (tsum_congr (fun k => (p.part_spec agg v d ht k _).2))

theorem sample_map [IsProbabilityMeasure μ] (ht : 0 < t)
    (h : Replicates μ X (p.events agg v d t)) (i : ℕ) :
    μ.map (X i) = p.law agg v d ht := by
  have := p.probability agg v d ht
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (h.1 i) hA]
  have he := (h.2.1 i _ hA).trans (p.law_events agg v d ht hA).symm
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

theorem sample_limit [IsProbabilityMeasure μ] (ht : 0 < t) (hs : p.load t ≤ 1/32)
    (h : Replicates μ X (p.events agg v d t)) :
    ∀ᵐ ω ∂μ, Tendsto (sampleMean X ω) atTop (𝓝 (p.contrast t agg v d)) := by
  have hd := p.sample_map agg v d ht h
  obtain ⟨hm,_,hi⟩ := h
  have hx : Integrable (X 0) μ := by
    have hl := p.integrable agg v d ht hs
    rw [← hd 0] at hl
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      (hm 0).aemeasurable).mp hl
  have he : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i =>
    ⟨(hm i).aemeasurable,(hm 0).aemeasurable, (hd i).trans (hd 0).symm⟩
  rw [← p.integral agg v d ht hs, ← hd 0,
    integral_map (hm 0).aemeasurable measurable_id.aestronglyMeasurable]
  exact strong_law_ae_real X hx hi he

end Rates

/-- Almost sure eventual success gives statistical consistency for the event. -/
theorem probability_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (A n))
    (h : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ A n) :
    Tendsto (fun n => μ.real (A n)) atTop (𝓝 1) := by
  have ht := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun n => (A n).indicator (1 : Ω → ℝ)) (f := fun _ => 1)
    (fun _ => 1) (fun n => (measurable_const.indicator (hm n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (fun ω => by
      by_cases he : ω ∈ A n <;> simp [he])) (by
      filter_upwards [h] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω] with n hn
      exact (Set.indicator_of_mem hn 1).symm)
  simpa only [integral_indicator_one (hm _),integral_const,probReal_univ,
    one_smul] using ht

end LocusQuartets
