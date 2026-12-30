module

public import LocusQuartets.Population
public import LocusQuartets.SpeciesBirthFirst

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets

open MeasureTheory Filter Topology

variable {α Ω : Type*} [Finite α] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℕ → Ω → Weights α} {z : ℝ}

/-- Positive true margins imply both the strict population comparison
on every quartet and unique optimality of the tree. -/
theorem population_recovery_of_margins {B : Geometry.Topology α}
    (hz : 0 ≤ z) (hs : z ≤ 1/32)
    (hw : ∀ i A C, Measurable (fun ω => W i ω A C)) (hcopies : CopyBound μ (W 0) z)
    (ho : ∀ f : Frame α, f.Shows B → ∃ b : Family,
      0 < b.mean z ∧ Replicates μ (difference W f) (b.events z)) :
    (∀ U, Integrable (fun ω => objective (W 0 ω) U) μ) ∧
    (∀ f : Frame α, f.Shows B → 0 < ∫ ω, difference W f 0 ω ∂μ) ∧
    (∀ U, Optimal (population μ (W 0)) U ↔ U = B) ∧ Selects μ W (fun U => U = B) := by
  have hi := hcopies.integrable hz (hw 0)
  have hp (f : Frame α) (hf : f.Shows B) : 0 < ∫ ω, difference W f 0 ω ∂μ := by
    obtain ⟨b,hb,hr⟩ := ho f hf
    rwa [(b.sample_integral hz hs hr 0).2]
  refine ⟨hi.objective_integrable,hp,hi.unique (fun f hf => ?_),unanimous hw ?_⟩
  · rw [hi.contrast]
    exact hp f hf
  · intro f hf
    obtain ⟨b,hb,hr⟩ := ho f hf
    filter_upwards [b.sample_limit hz hs hr] with ω hω
    exact (tendsto_order.mp hω).1 0 hb

theorem quadratic_population {B : Geometry.Topology α} {agg : Bool} {m x : ℝ}
    (hz : 0 ≤ z) (hs : z ≤ 1/32) (hm : 0 ≤ m)
    (hx : 0 < x) (hu : x ≤ 1) (hl : 4*(16*z*m + 97*z^2) ≤ x)
    (hw : ∀ i A C, Measurable (fun ω => W i ω A C)) (hcopies : CopyBound μ (W 0) z)
    (ho : ∀ f : Frame α, f.Shows B → ∃ b, Reduced agg m x b ∧
      Replicates μ (difference W f) (b.events z)) :
    (∀ U, Integrable (fun ω => objective (W 0 ω) U) μ) ∧
    (∀ f : Frame α, f.Shows B → 0 < ∫ ω, difference W f 0 ω ∂μ) ∧
    (∀ U, Optimal (population μ (W 0)) U ↔ U = B) ∧ Selects μ W (fun U => U = B) := by
  apply population_recovery_of_margins hz hs hw hcopies
  intro f hf
  obtain ⟨b,hb,hr⟩ := ho f hf
  exact ⟨b,hb.positive hz hs hm hx hu hl,hr⟩

namespace Species

open Kingman.Bounded

variable [DecidableEq α] {B : Full α}

omit [Finite α] in
theorem Full.zero_margin {f : Frame α} {b : Family}
    (h : ∀ F, (b 0).run F = B.ordinary f F) : 0 < b.mean 0 := by
  unfold Family.mean
  rw [tsum_eq_single 0, h, B.ordinary_law, fair_id]
  · have hs : 0 < B.tree.span (focus f) :=
      Tree.span_pos B.valid (by rw [B.count,focus_card]; decide)
    simpa [proposals] using (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs))
  · intro i hi
    simp [proposals,zero_pow hi]

/-- For zero locus rates only the ordinary coalescent row contributes.
There is no restriction on the height of the species tree. -/
theorem Full.population_zero (B : Full α)
    (hw : ∀ i A C, Measurable (fun ω => W i ω A C)) (hcopies : CopyBound μ (W 0) 0)
    (ho : ∀ f : Frame α, f.Shows B.topology → ∃ b : Family,
      (∀ F, (b 0).run F = B.ordinary f F) ∧ Replicates μ (difference W f) (b.events 0)) :
    (∀ U, Integrable (fun ω => objective (W 0 ω) U) μ) ∧
    (∀ f : Frame α, f.Shows B.topology → 0 < ∫ ω, difference W f 0 ω ∂μ) ∧
    (∀ U, Optimal (population μ (W 0)) U ↔ U = B.topology) ∧
      Selects μ W (fun U => U = B.topology) := by
  apply population_recovery_of_margins (le_refl 0) (by norm_num) hw hcopies
  intro f hf
  obtain ⟨b,hb,hr⟩ := ho f hf
  exact ⟨b,Full.zero_margin hb,hr⟩

/-- Recovery under the physical height and minimum internal duration
conditions. The single-proposal report is needed only at positive load. -/
theorem Clock.population_recovery (p : Clock B) (agg : Bool) (hn : 4 ≤ B.tree.tips.card)
    (hs : p.load ≤ 1/32) (hH : 2*p.lower*B.tree.height ≤ 1)
    (hl : p.threshold * B.tree.height^2 ≤ B.minimumDuration hn)
    (hw : ∀ i A C, Measurable (fun ω => W i ω A C)) (hcopies : CopyBound μ (W 0) p.load)
    (ho : ∀ f : Frame α, ∀ hf : f.Shows B.topology, ∃ b : Family,
      (∀ F, (b 0).run F = B.ordinary f F) ∧
      (0 < p.load → ∃ d, ∀ F, (b 1).run F = p.oneRow hf agg d F) ∧
      Replicates μ (difference W f) (b.events p.load)) :
    (∀ U, Integrable (fun ω => objective (W 0 ω) U) μ) ∧
    (∀ f : Frame α, f.Shows B.topology → 0 < ∫ ω, difference W f 0 ω ∂μ) ∧
    (∀ U, Optimal (population μ (W 0)) U ↔ U = B.topology) ∧
      Selects μ W (fun U => U = B.topology) := by
  rcases p.load_ge.eq_or_lt with hz | hz
  · apply B.population_zero hw (hz.symm ▸ hcopies)
    intro f hf
    obtain ⟨b,hb,_,hr⟩ := ho f hf
    exact ⟨b,hb,hz.symm ▸ hr⟩
  apply quadratic_population (agg := agg) hz.le hs p.exposure_ge
    (lt_min zero_lt_one (mul_pos p.lower_pos (B.minimumDuration_pos hn)))
    (min_le_left _ _) (p.required hn hH hl) hw hcopies
  intro f hf
  obtain ⟨b,h₀,h₁,hr⟩ := ho f hf
  obtain ⟨d,hd⟩ := h₁ hz
  exact ⟨b,(B.short hn p.lower_pos.le (fun i hi => (p.rates i hi).1) f h₀
    (p.single hf agg d hd)).reduced,hr⟩

end Species
end LocusQuartets
