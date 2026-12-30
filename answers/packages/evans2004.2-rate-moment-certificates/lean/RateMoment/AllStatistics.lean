module

public import RateMoment.Residual

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open MeasureTheory Set Filter Topology

variable {Y : Type*}

theorem same_law_statistic {μ ν : Measure ℝ} {fin : Bool}
    (hm : μ ∈ lawClass 0 fin none) (hn : ν ∈ lawClass 0 fin none)
    (h4 : lawLaplace μ 4 = lawLaplace ν 4) (hc : constantRate μ = constantRate ν)
    {H : Measure ℝ → Y} (hid : statisticIdentified 0 (lawClass 0 fin none) H) :
    H μ = H ν := by
  by_cases h : ∃ a : ℝ, 0 < a ∧ μ = Measure.dirac a
  · have hn' : ∃ b : ℝ, 0 < b ∧ ν = Measure.dirac b := by
      by_contra h'
      simp [constantRate,h,h'] at hc
    obtain ⟨a,_,ha⟩ := h
    obtain ⟨b,_,hb⟩ := hn'
    simp only [ha,hb,lawLaplace,integral_dirac,Real.exp_eq_exp] at h4
    rw [ha,hb,show a = b by linarith]
  · have hm0 : constantRate μ = 0 := ite_eq_right h
    exact nonconstant_identification hm hn hm0 (hc.symm.trans hm0) h4 hid

/-- `thm:all` With no moment data, the fixed contrast and the point-mass test suffice. -/
theorem arbitrary_statistic_iff (fin : Bool) (H : Measure ℝ → Y) :
    statisticIdentified 0 (lawClass 0 fin none) H ↔
      ∃ g : ℝ × ℝ → Y, ∀ μ ∈ lawClass 0 fin none,
        H μ = g (lawLaplace μ 4,constantRate μ) := by
  constructor
  · intro hid
    let P := fun x => ∃ μ ∈ lawClass 0 fin none, (lawLaplace μ 4,constantRate μ) = x
    let g := fun x => if h : P x then H (Classical.choose h) else H 0
    refine ⟨g,fun μ hm => ?_⟩
    have hex : P (lawLaplace μ 4,constantRate μ) := ⟨μ,hm,rfl⟩
    have hp := Classical.choose_spec hex
    unfold g
    rw [dite_eq_left hex]
    exact same_law_statistic hm hp.1 (congrArg Prod.fst hp.2.symm)
      (congrArg Prod.snd hp.2.symm) hid
  · rintro ⟨g,hg⟩ μ hm ν hn u t hu ht he hh
    have hl : lawLaplace μ 4 = lawLaplace ν 4 := (law_tripod_iff hm.1 hn.1 hu ht).mp hh 0
    have hc := constant_rate_identified 0 fin none μ hm ν hn u t hu ht he hh
    rw [hg μ hm,hg ν hn,hl,hc]

end RateMoment
