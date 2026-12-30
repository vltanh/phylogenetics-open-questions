module

public import LocusQuartets.Selection

@[expose] public noncomputable section

namespace LocusQuartets

open Filter Topology MeasureTheory ProbabilityTheory

/-- Score reports conditioned on the number of locus proposals. -/
abbrev Family := (k : ℕ) → Menu k

namespace Family

variable (b : Family) {z : ℝ}

def events (b : Family) (z : ℝ) (A : Set ℝ) :=
  ∑' k, proposals z k * (b k).run (A.indicator 1)

def mean (b : Family) (z : ℝ) :=
  ∑' k, proposals z k * (b k).run id

theorem law (hz : 0 ≤ z) (k : ℕ) :
    FiniteLaw (fun f => proposals z k * (b k).run f) :=
  (b k).law.mul (proposals_nonneg hz k)

def part (hz : 0 ≤ z) (k : ℕ) := (b.law hz k).choose

theorem part_spec (hz : 0 ≤ z) (k : ℕ) (f : ℝ → ℝ) :
    Integrable f (b.part hz k) ∧ (∫ x, f x ∂b.part hz k) = proposals z k * (b k).run f :=
  (b.law hz k).choose_spec f

theorem part_univ (hz : 0 ≤ z) (k : ℕ) :
    b.part hz k Set.univ = ENNReal.ofReal (proposals z k) := by
  obtain ⟨hi,he⟩ := b.part_spec hz k 1
  have : IsFiniteMeasure (b.part hz k) :=
    (integrable_const_iff (c := (1:ℝ))).mp hi |>.resolve_left one_ne_zero
  change (∫ _ : ℝ, (1:ℝ) ∂b.part hz k) = _ at he
  rw [integral_const,smul_eq_mul,mul_one,Menu.one,mul_one] at he
  rw [← he,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

def distribution (hz : 0 ≤ z) : Measure ℝ := Measure.sum (b.part hz)

theorem probability (hz : 0 ≤ z) : IsProbabilityMeasure (b.distribution hz) := by
  constructor
  rw [distribution, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [part_univ]
  have h := proposals_sum hz
  rw [← ENNReal.ofReal_tsum_of_nonneg (proposals_nonneg hz)
    h.summable,h.tsum_eq, ENNReal.ofReal_one]

theorem integrable (hz : 0 ≤ z) (hs : z ≤ 1/32) : Integrable id (b.distribution hz) := by
  apply integrable_sum_measure (fun k => (b.part_spec hz k id).1)
  have h := (proposal_tail hz hs (fun k => (b k).run (fun x => ‖x‖))
    (fun k => (b k).absolute_bound)).1
  simpa only [id_eq, (b.part_spec hz _ (fun x => ‖x‖)).2] using h

theorem integral (hz : 0 ≤ z) (hs : z ≤ 1/32) :
    (∫ x, id x ∂b.distribution hz) = b.mean z :=
  (integral_sum_measure (b.integrable hz hs)).trans
    (tsum_congr (fun k => (b.part_spec hz k id).2))

theorem probabilities (hz : 0 ≤ z) {A : Set ℝ} (hA : MeasurableSet A) :
    (b.distribution hz).real A = b.events z A := by
  have := b.probability hz
  have hi : Integrable (A.indicator (1 : ℝ → ℝ)) (b.distribution hz) :=
    (integrable_const 1).indicator hA
  rw [← integral_indicator_one hA]
  exact (integral_sum_measure hi).trans
    (tsum_congr (fun k => (b.part_spec hz k _).2))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ}

theorem sample_map (hz : 0 ≤ z) (h : Replicates μ X (b.events z)) (i : ℕ) :
    μ.map (X i) = b.distribution hz := by
  have := b.probability hz
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (h.1 i) hA]
  have he := (h.2.1 i _ hA).trans (b.probabilities hz hA).symm
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

theorem sample_integral (hz : 0 ≤ z) (hs : z ≤ 1/32)
    (h : Replicates μ X (b.events z)) (i : ℕ) :
    Integrable (X i) μ ∧ (∫ ω, X i ω ∂μ) = b.mean z := by
  have hd := b.sample_map hz h i
  have hl := b.integrable hz hs
  rw [← hd] at hl
  exact ⟨(integrable_map_measure measurable_id.aestronglyMeasurable
    (h.1 i).aemeasurable).mp hl, by rw [← b.integral hz hs, ← hd,
    integral_map (h.1 i).aemeasurable measurable_id.aestronglyMeasurable]; rfl⟩

theorem sample_limit (hz : 0 ≤ z) (hs : z ≤ 1/32) (h : Replicates μ X (b.events z)) :
    ∀ᵐ ω ∂μ, Tendsto (sampleMean X ω) atTop (𝓝 (b.mean z)) := by
  have hd := b.sample_map hz h
  obtain ⟨hi,he⟩ := b.sample_integral hz hs h 0
  have hid : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i =>
    ⟨(h.1 i).aemeasurable,(h.1 0).aemeasurable, (hd i).trans (hd 0).symm⟩
  rw [← he]
  exact strong_law_ae_real X hi h.2.2 hid

end Family

end LocusQuartets
