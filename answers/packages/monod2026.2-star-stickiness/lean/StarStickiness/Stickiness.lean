module

public import StarStickiness.Scores

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

open MeasureTheory ProbabilityTheory

variable {X Ω : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem empirical_cuts (hn : 3 ≤ Fintype.card X)
    (x : ℕ → LeafPair X → ℝ) (m : ℕ) (hu : ∀ i, Ultra (x i))
    {z : LeafPair X → ℝ} (hz : Ultra z) :
    empirical x m z ↔ ∀ w, active z w → 0 ≤ ∑ i ∈ range m, cutScore z w (x i) := by
  rw [empirical,Proofs.optimal_iff_active hn _ _ (fun _ => zero_le_one) (fun i => hu _) hz]
  simp only [slope_score x]

theorem Proofs.iid_eventual (hn : 3 ≤ Fintype.card X)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y) (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → LeafPair X → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) {z : LeafPair X → ℝ} (hz : Ultra z) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empirical (fun i => data i ω) m z) ↔ persistent law z := by
  have := inhabited_pairs hn
  have hU : ∀ᵐ ω ∂μ, ∀ i, Ultra (data i ω) :=
    ae_all_iff.mpr fun i => (hm i).quasiMeasurePreserving.ae hu
  have hs (w : Finset (LeafPair X)) :
      (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, 0 ≤ ∑ i ∈ range m, cutScore z w (data i ω)) ↔
        0 < expectedSlope (law.map fun y => y-z) w ∨ ∀ᵐ y ∂law, cutScore z w y = 0 := by
    obtain ⟨hi',hi''⟩ := score_integrable law h2 z w
    rw [iid_sign μ law data hm hind _ (score_measurable z w) hi' hi'',score_mean]
  constructor
  · intro h w ha
    apply (hs w).mp
    filter_upwards [hU,h] with ω hω hx
    filter_upwards [hx] with m h'
    exact (empirical_cuts hn _ m hω hz).mp h' w ha
  intro h
  have hh : ∀ᵐ ω ∂μ, ∀ w, active z w →
      ∀ᶠ m in atTop, 0 ≤ ∑ i ∈ range m, cutScore z w (data i ω) :=
    ae_all_iff.mpr fun w => ae_all_iff.mpr fun ha => (hs w).mpr (h w ha)
  filter_upwards [hU,hh] with ω hω h'
  filter_upwards [eventually_all.mpr fun w => eventually_all.mpr (h' w)] with m he
  exact (empirical_cuts hn _ m hω hz).mpr he

theorem Proofs.iid_unique (hn : 3 ≤ Fintype.card X)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y) (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → LeafPair X → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) {z : LeafPair X → ℝ} (hz : Ultra z) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, identified (fun i => data i ω) m z) ↔
      persistent law z ∧ (sharp law z ∨ 0 < law (atomSet z)) := by
  have := inhabited_pairs hn
  have hU : ∀ᵐ ω ∂μ, ∀ i, Ultra (data i ω) :=
    ae_all_iff.mpr fun i => (hm i).quasiMeasurePreserving.ae hu
  have he := Proofs.iid_eventual hn μ law hu h2 data hm hind hz
  constructor
  · intro h
    have hp := he.mp (h.mono fun _ hw => hw.mono fun _ hx => hx.1)
    refine ⟨hp,?_⟩
    by_cases ha : 0 < law (atomSet z)
    · exact Or.inr ha
    have hnz : ∀ᵐ ω ∂μ, ∀ i, data i ω ∉ atomSet z := by
      have hn' : ∀ᵐ y ∂law, y ∉ atomSet z := by simpa [ae_iff] using nonpos_iff_eq_zero.mp (not_lt.mp ha)
      exact ae_all_iff.mpr fun i => (hm i).quasiMeasurePreserving.ae hn'
    left
    intro w hw hn' hf
    rcases hp w hw with hpos|hz'
    · exact hpos
    have h0 : ∀ᵐ ω ∂μ, ∀ i, cutScore z w (data i ω) = 0 :=
      ae_all_iff.mpr fun i => (hm i).quasiMeasurePreserving.ae hz'
    obtain ⟨ω,hω,hne,hzero⟩ := (h.and (hnz.and h0)).exists
    obtain ⟨m,hh⟩ := hω.exists
    exact (identified_direction hn _ _ hz hh w hw hn' hf (fun i => hne i.val)
      (fun i => hzero i.val)).elim
  rintro ⟨hp,hs|ha⟩
  · have hh : ∀ᵐ ω ∂μ, ∀ w, active z w → w.Nonempty → w ≠ univ →
        ∀ᶠ m in atTop, 0 < ∑ i ∈ range m, cutScore z w (data i ω) := by
      simp only [ae_all_iff]
      intro w hw hn' hf
      apply iid_positive μ law data hm hind _ (score_measurable z w) (score_integrable law h2 z w).1
      rw [score_mean]
      exact hs w hw hn' hf
    filter_upwards [hU,hh,he.mpr hp] with ω hω h' hopt
    have hstrict : ∀ᶠ m in atTop, ∀ w, active z w → w.Nonempty → w ≠ univ →
        0 < ∑ i ∈ range m, cutScore z w (data i ω) := by
      simpa only [Filter.eventually_all] using h'
    filter_upwards [hopt,hstrict] with m h hs'
    exact identified_strict hn _ _ hz hω h hs'
  filter_upwards [hU,he.mpr hp,iid_hits μ law data hm hind (atomSet_measurable z) ha]
    with ω hω hopt hh
  filter_upwards [hopt,hh] with m h hhit
  exact identified_atom hn _ _ hz hω h hhit

end StarStickinessDraft
