module

public import RateMoment.Smoothing
public import RateMoment.EdgeClasses

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open MeasureTheory Set Filter Topology

variable {d : ℕ} {fin : Bool} {cap : Option ℝ} {Y : Type*}

theorem same_statistic [TopologicalSpace Y] [T2Space Y]
    (hc : ∀ M : ℝ, cap = some M → 1 ≤ M)
    {H : Measure ℝ → Y} (hH : mixtureContinuous (lawClass d fin cap) H)
    (hid : statisticIdentified d (lawClass d fin cap) H)
    {μ ν : Measure ℝ} (hm : μ ∈ lawClass d fin cap) (hn : ν ∈ lawClass d fin cap)
    (he : lawSummary d μ = lawSummary d ν) : H μ = H ν := by
  by_cases h1 : cap = some 1
  · subst cap
    rw [cap_one_dirac hm,cap_one_dirac hn]
  obtain ⟨τ,hτ,ht⟩ := smoothed_identification (Y := Y) d fin cap (cap_strict hc h1)
  have hs : τ ∈ lawClass d fin cap := finite_lawClass hτ
  apply tendsto_nhds_unique_of_eventuallyEq (hH μ hm τ hs) (hH ν hn τ hs)
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with e he'
  exact ht μ hm ν hn he e he' H hid

/-- `thm:statistic` A mixture-continuous statistic is identified exactly when it factors through the summary. -/
theorem statistic_identified_iff [TopologicalSpace Y] [T2Space Y]
    (d : ℕ) (fin : Bool) (cap : Option ℝ) (hc : ∀ M : ℝ, cap = some M → 1 ≤ M)
    (H : Measure ℝ → Y) (hH : mixtureContinuous (lawClass d fin cap) H) :
    statisticIdentified d (lawClass d fin cap) H ↔
      ∃ g : ((Fin (d+1) → ℝ) × ℝ) → Y, ∀ μ ∈ lawClass d fin cap, H μ = g (lawSummary d μ) := by
  constructor
  · intro hid
    let P := fun x => ∃ μ ∈ lawClass d fin cap, lawSummary d μ = x
    let g := fun x => if h : P x then H (Classical.choose h) else H 0
    refine ⟨g,fun μ hm => ?_⟩
    have hex : P (lawSummary d μ) := ⟨μ,hm,rfl⟩
    have hp := Classical.choose_spec hex
    unfold g
    rw [dite_eq_left hex]
    exact same_statistic hc hH hid hm hp.1 hp.2.symm
  · rintro ⟨g,hg⟩ μ hm ν hn u t hu ht he hh
    have hl : lawLaplace μ 4 = lawLaplace ν 4 := (law_tripod_iff hm.1 hn.1 hu ht).mp hh 0
    rw [hg μ hm,hg ν hn,summary_iff.mpr ⟨he,hl⟩]

end RateMoment
