module

public import LocusQuartets.SpeciesBirthObservation
public import LocusQuartets.PopulationNormalization
public import LocusQuartets.PopulationSpecies

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species.Observation

open MeasureTheory Filter Topology
open LocusQuartets.Frame (cross)
open scoped Classical

variable {α Ω : Type*} [DecidableEq α] {B : Full α}
    [MeasurableSpace Ω] {p : Clock B} {agg : Bool} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : Ω → ℕ} {S : Set Ω} {G : ∀ ω, Tagged α (K ω)}

section
variable [Finite α] (h : Observation p agg μ K S G)

include h

omit h [Finite α] [IsProbabilityMeasure μ] in
theorem copy_limit (f : Frame α) :
    ∀ᵐ ω ∂μ, |f.weight ((G ω).weights agg)| ≤ ((K ω:ℝ)+1)^4 := by
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Tagged.frame,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (G ω).bound agg f

omit [IsProbabilityMeasure μ] in
theorem copies : CopyBound μ (fun ω => (G ω).weights agg) p.load :=
  ⟨K,⟨h.count,h.proposal⟩,copy_limit⟩

theorem integral (hs : p.load ≤ 1/32) {f : Frame α} (hf : f.Shows B.topology) :
    ∃ d, (∫ ω, ((G ω).weight agg f : ℝ) - (G ω).weight agg (cross f) ∂μ) =
      (p.family hf agg d).mean p.load := by
  obtain ⟨d,hd⟩ := h.sample.product f hf
  let X (ω : Ω) := f.weight ((G ω).weights agg) - (cross f).weight ((G ω).weights agg)
  have hx : Measurable X := (h.measurable _ _).sub (h.measurable _ _)
  have hm := integral_map (μ := Measure.infinitePi (fun _ : ℕ => μ))
    (measurable_pi_apply (0 : ℕ)).aemeasurable hx.aestronglyMeasurable
  rw [Measure.infinitePi_map_eval] at hm
  have he := hm.trans ((p.family hf agg d).sample_integral p.load_ge hs hd 0).2
  exact ⟨d,by simpa only [X,Tagged.frame] using he⟩

/-- Expected margin of the actual tagged counts on one quartet. -/
theorem margin (hn : 4 ≤ B.tree.tips.card) (hs : p.load ≤ 1/32)
    (hH : 2*p.lower*B.tree.height ≤ 1) {f : Frame α} (hf : f.Shows B.topology) :
    p.lower * B.minimumDuration hn / 4 -
        (16*p.rate*p.ordinary + 97*p.rate^2)*B.tree.height^2 <
      ∫ ω, ((G ω).weight agg f : ℝ) - (G ω).weight agg (cross f) ∂μ := by
  obtain ⟨d,hd⟩ := h.integral hs hf
  exact (p.lower_bound hf agg d hn hs hH).trans_eq hd.symm

theorem population (hn : 4 ≤ B.tree.tips.card)
    (hs : 0 < p.rate → p.load ≤ 1/32 ∧ 2*p.lower*B.tree.height ≤ 1 ∧
      p.threshold * B.tree.height^2 ≤ B.minimumDuration hn) :
    (∀ f : Frame α, f.Shows B.topology →
      0 < ∫ ω, ((G ω).weight agg f : ℝ) - (G ω).weight agg (cross f) ∂μ) ∧
    (∀ U, Optimal (LocusQuartets.population μ (fun ω => (G ω).weights agg)) U ↔ U = B.topology) ∧
    Selects (Measure.infinitePi (fun _ : ℕ => μ))
      (fun i ω => (G (ω i)).weights agg) (fun U => U = B.topology) := by
  rcases p.rate_ge.eq_or_lt with hr | hr
  · have hz : p.load = 0 := by rw [Clock.load,← hr,zero_mul]
    have hi := h.copies.integrable p.load_ge h.measurable
    have hp (f : Frame α) (hf : f.Shows B.topology) :
        0 < ∫ ω, ((G ω).weight agg f : ℝ) - (G ω).weight agg (cross f) ∂μ := by
      obtain ⟨d,hd⟩ := h.integral (by rw [hz]; norm_num) hf
      rw [hd,hz]
      exact Full.zero_margin (p.run_zero hf agg d)
    have hw (i : ℕ) (A C : Set α) :
        Measurable (fun ω : ℕ → Ω => (G (ω i)).weights agg A C) :=
      (h.measurable A C).comp (measurable_pi_apply i)
    refine ⟨hp,hi.unique (fun f hf => ?_),?_⟩
    · rw [hi.contrast]
      simpa only [Tagged.frame] using hp f hf
    apply (B.population_zero hw (hz ▸ h.copies.product 0) ?_).2.2.2
    intro f hf
    obtain ⟨d,hd⟩ := h.sample.product f hf
    exact ⟨_,p.run_zero hf agg d,hz ▸ hd⟩
  obtain ⟨hz,hH,hl⟩ := hs hr
  obtain ⟨_,hm,ho,he⟩ := h.sample.population hn hz hH hl copy_limit
  exact ⟨by simpa only [Tagged.frame] using hm,ho,he⟩

end

variable [Fintype α]

/-- The unordered quartet objective of a single family. -/
def score (agg : Bool) {k : ℕ} (g : Tagged α k) (U : Geometry.Topology α) :=
  quartetObjective (g.weights agg) U

/-- The set of empirical maximizers consists of the species topology alone. -/
def success (B : Full α) (agg : Bool) (G : ∀ ω, Tagged α (K ω)) (ω : ℕ → Ω) (m : ℕ) :=
  ∀ T, Optimal (fun U => sampleMean (fun i ξ => score agg (G (ξ i)) U) ω m) T ↔
    T = B.topology

omit [MeasurableSpace Ω] in
private theorem success_iff (B : Full α) (agg : Bool) (G : ∀ ω, Tagged α (K ω))
    (ω : ℕ → Ω) (m : ℕ) :
    success B agg G ω m ↔ Wins (fun U => U = B.topology)
      (scores (fun i ξ => (G (ξ i)).weights agg) ω m) := by
  let V := fun (i : ℕ) (ξ : ℕ → Ω) => (G (ξ i)).weights agg
  have he (T : Geometry.Topology α) := scores_iff_quartets (V := V) (ω := ω)
    (fun i => (G (ω i)).symmetric agg) m T
  constructor
  · exact fun h T ht => (h T).mp ((he T).mp ht)
  intro h T
  refine (he T).symm.trans ⟨h T,?_⟩
  rintro rfl
  let := Fintype.ofFinite (Geometry.Topology α)
  obtain ⟨U,_,hu⟩ := Finset.exists_max_image Finset.univ (scores V ω m)
    ⟨B.topology,Finset.mem_univ _⟩
  have ho : Optimal (scores V ω m) U := fun T => hu T (Finset.mem_univ _)
  exact h U ho ▸ ho

/-- Recovery for the sum of the displayed weights over unordered quartets.
There is no height restriction at zero locus event rate. -/
theorem recovery (h : Observation p agg μ K S G) (hn : 4 ≤ B.tree.tips.card)
    (hs : 0 < p.rate → p.load ≤ 1/32 ∧ 2*p.lower*B.tree.height ≤ 1 ∧
      p.threshold * B.tree.height^2 ≤ B.minimumDuration hn) :
    (∀ U, Integrable (fun ω => score agg (G ω) U) μ) ∧
    (∀ f : Frame α, f.Shows B.topology →
      0 < ∫ ω, ((G ω).weight agg f : ℝ) - (G ω).weight agg (cross f) ∂μ) ∧
    (∀ T, Optimal (fun U => ∫ ω, score agg (G ω) U ∂μ) T ↔ T = B.topology) ∧
    (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ᶠ m in atTop, success B agg G ω m) ∧
    Tendsto (fun m => (Measure.infinitePi (fun _ : ℕ => μ)).real
      {ω | success B agg G ω m}) atTop (𝓝 1) := by
  have hy : ∀ᵐ ω ∂μ, SymmetricWeights ((G ω).weights agg) :=
    Filter.Eventually.of_forall fun ω => (G ω).symmetric agg
  refine ⟨(h.copies.integrable p.load_ge h.measurable).quartet_integrable hy,?_⟩
  simp only [success_iff]
  have he (T : Geometry.Topology α) :
      Optimal (LocusQuartets.population μ (fun ω => (G ω).weights agg)) T ↔
        Optimal (fun U => ∫ ω, score agg (G ω) U ∂μ) T := population_iff_quartets hy T
  simp only [← he]
  exact h.population hn hs

end LocusQuartets.Species.Observation
