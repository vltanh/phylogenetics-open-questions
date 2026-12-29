module

public import StarStickiness.FanMean

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem empirical_compare {G : Fan E} {x : ℕ → E → ℝ} {m : ℕ} {z : E → ℝ}
    (h : empiricalUnique G x m z) : empiricalMean G x m z := by
  intro u hu
  rcases (radius_nn (u-z)).eq_or_lt with he|hr
  · exact (sample_agree he.symm _ _).ge
  exact (h u hu hr).le

theorem fan_unique_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) {G : Fan E} {z : E → ℝ}
    (h : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empiricalUnique G (fun i => data i ω) m z) :
    fanUnique G law z := by
  intro u hu hr
  rcases (iid_delta_sign μ law h2 data hm hind z u).mp
      (h.mono fun _ hh => hh.mono fun _ he => (he u hu hr).le) with hwin|ht
  · exact hwin
  obtain ⟨ω,hw,he⟩ := (h.and (iid_same μ law data hm ht)).exists
  obtain ⟨m,h'⟩ := hw.exists
  exact False.elim ((h' u hu hr).ne (he m).symm)

theorem fan_unique_necessary (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) {G : Fan E} {z : E → ℝ}
    (h : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empiricalUnique G (fun i => data i ω) m z) :
    signCondition G law z ∧ (allSharp G law z ∨ 0 < law (atomSet z)) := by
  have hs := iid_local_sign μ law h2 data hm hind
    (h.mono fun _ hh => hh.mono fun _ he => empirical_compare he)
  refine ⟨hs,?_⟩
  by_cases ha : 0 < law (atomSet z)
  · exact Or.inr ha
  have hnz : ∀ᵐ ω ∂μ, ∀ i, data i ω ∉ atomSet z := by
    have hn' : ∀ᵐ y ∂law, y ∉ atomSet z := by
      simpa [ae_iff] using nonpos_iff_eq_zero.mp (not_lt.mp ha)
    exact ae_all_iff.mpr fun i => (hm i).quasiMeasurePreserving.ae hn'
  left
  intro d hd
  rcases hs d hd with hpos|hz'
  · exact hpos
  have h0 : ∀ᵐ ω ∂μ, ∀ i, score z d (data i ω) = 0 :=
    ae_all_iff.mpr fun i => (hm i).quasiMeasurePreserving.ae hz'
  obtain ⟨ω,hω,hne,hzero⟩ := (h.and (hnz.and h0)).exists
  obtain ⟨m,hh⟩ := hω.exists
  obtain ⟨he,C,hC,ht⟩ := hd
  obtain ⟨u,hu,hr,he⟩ := cone_flat (fun _ : Fin m => 1) (fun i : Fin m => data i.val ω) ht
    he.1 (fun i => hzero i.val) (fun i => hne i.val)
  exact False.elim ((hh u ⟨C,hC,hu⟩ hr).ne he.symm)

omit [Nonempty E] in
theorem cone_equiv {C : Finset (Facet E)} {u z : E → ℝ} (hu : fits C u)
    (h : Radius (u-z) = 0) : fits C z := by
  intro q hq
  have hg : gap q (u-z) = 0 := by
    unfold gap
    rw [constant_of_radius h q.1 q.2.2.1,constant_of_radius h q.2.1 q.2.2.2]
    ring
  rw [gap_sub,sub_eq_zero] at hg
  exact (hu q hq).trans_eq hg

theorem iid_strict_cone (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) {G : Fan E} {z : E → ℝ} (hu : fanUnique G law z)
    (hs : signCondition G law z) (hp : allSharp G law z ∨ 0 < law (atomSet z))
    (C : Finset (Facet E)) (hc : C ∈ G) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ v, fits C v → 0 < Radius (v-z) →
      prefixLoss (fun i => data i ω) m z < prefixLoss (fun i => data i ω) m v := by
  by_cases hz : fits C z
  · rcases hp with hstrict|ha
    · filter_upwards [iid_sharp μ law h2 data hm hind hstrict] with ω hw
      filter_upwards [hw] with m he v hv hr
      exact cone_strict (fun _ : Fin m => 1) (fun i : Fin m => data i.val ω)
        (fun _ => zero_le_one) hz (fun d hd ht => he d ⟨hd,C,hc,ht⟩) hv hr
    have hh := (iid_incident μ law h2 data hm hind G z).mp hs
    filter_upwards [hh,iid_hits μ law data hm hind (atomSet_measurable z) ha] with ω hw hh'
    filter_upwards [hw,hh'] with m he hh'' v hv hr
    obtain ⟨i,hi⟩ := hh''
    exact cone_atom (fun _ : Fin m => 1) (fun j : Fin m => data j.val ω)
      (fun _ => zero_le_one) hz (fun d hd ht => he d ⟨hd,C,hc,ht⟩) ⟨i,zero_lt_one,hi⟩ hv hr
  have hlt (v) (hv : fits C v) : PopulationLoss law z < PopulationLoss law v :=
    hu v ⟨C,hc,hv⟩ (lt_of_le_of_ne (radius_nn _) fun h => hz (cone_equiv hv h.symm))
  exact (iid_exclusion μ law h2 data hm hind hlt).mono fun _ hh => hh.mono fun _ he v hv _ => he _ hv

theorem Proofs.iid_fan_unique (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hind : iIndepFun data μ) (G : Fan E) (z : E → ℝ) :
    (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, empiricalUnique G (fun i => data i ω) m z) ↔
      fanUnique G law z ∧ signCondition G law z ∧ (allSharp G law z ∨ 0 < law (atomSet z)) := by
  constructor
  · exact fun h => ⟨fan_unique_law μ law h2 data hm hind h,
      fan_unique_necessary μ law h2 data hm hind h⟩
  rintro ⟨hu,hs,hp⟩
  have hh : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ C ∈ G, ∀ v, fits C v → 0 < Radius (v-z) →
      prefixLoss (fun i => data i ω) m z < prefixLoss (fun i => data i ω) m v :=
    ae_eventually_finite G.finite_toSet (iid_strict_cone μ law h2 data hm hind hu hs hp)
  filter_upwards [hh] with ω hw
  filter_upwards [hw] with m he v hv hr
  obtain ⟨C,hC,hv⟩ := hv
  exact he C hC v hv hr

end StarStickinessDraft
