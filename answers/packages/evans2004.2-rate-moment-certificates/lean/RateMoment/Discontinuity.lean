module

public import RateMoment.Statistics

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open MeasureTheory Set Filter Topology

/-- `prop:boundary` The joint table always detects a constant rate. -/
theorem constant_rate_identified (d : ℕ) (fin : Bool) (cap : Option ℝ) :
    statisticIdentified d (lawClass d fin cap) constantRate := by
  intro μ hm ν hn u t hu ht _ h
  have eq := (law_tripod_iff hm.1 hn.1 hu ht).mp h
  have he : lawLaplace μ u = lawLaplace ν t := eq 1
  have he' : lawLaplace μ (2*u) = lawLaplace ν (2*t) := eq 2
  rw [constantRate,constantRate,← point_mass_iff hm.1 (by linarith : 0 < u),
    ← point_mass_iff hn.1 (by linarith : 0 < t),he,he']

theorem dirac_lawClass (d : ℕ) (fin : Bool) {a : ℝ} (ha : 0 < a) :
    Measure.dirac a ∈ lawClass d fin none := by
  refine ⟨⟨inferInstance,?_,fun k _ => integrable_dirac (by finiteness)⟩,?_,by simp⟩
  · rwa [ae_dirac_eq]
  · intro _
    exact ⟨{a},finite_singleton _,by simp [ae_dirac_eq]⟩

/-- `prop:boundary` The fixed transform alone cannot detect a constant rate. -/
theorem constant_rate_witness (fin : Bool) :
    ∃ μ ∈ lawClass 0 fin none, ∃ ν ∈ lawClass 0 fin none,
      lawSummary 0 μ = lawSummary 0 ν ∧ constantRate μ ≠ constantRate ν := by
  have h1 := dirac_lawClass 0 fin (by norm_num : (0 : ℝ) < 1)
  have h2 := dirac_lawClass 0 fin (by norm_num : (0 : ℝ) < 2)
  have h3 := dirac_lawClass 0 fin (by norm_num : (0 : ℝ) < 3)
  let z := Real.exp (-4)
  let a := 1/(1+z)
  have hz : 0 < z := Real.exp_pos _
  have ha : 0 < a := by unfold a; positivity
  have hb : a < 1 := (div_lt_one (by linarith : 0 < 1+z)).mpr (by linarith)
  let ν := lawMix (Measure.dirac 1) (Measure.dirac 3) a
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le,hb.le⟩
  have hn : ν ∈ lawClass 0 fin none := lawMix_mem h1 h3 ha'
  refine ⟨_,h2,ν,hn,summary_iff.mpr ⟨?_,?_⟩,?_⟩
  · intro k hk
    have := hn.1.1
    rw [Nat.eq_zero_of_le_zero hk]
    simp [lawMoment]
  · unfold ν
    rw [lawLaplace_mix h1.1 h3.1 ha' (by norm_num : (0:ℝ) ≤ 4)]
    have h2z : Real.exp (-4 * 2) = z^2 := by
      rw [show (-4:ℝ) * 2 = -4 + -4 by ring,Real.exp_add,sq]
    have h3z : Real.exp (-4 * 3) = z^3 := by
      rw [show (-4:ℝ) * 3 = -4 * 2 + -4 by ring,Real.exp_add,h2z,pow_succ z 2]
    simp only [lawLaplace,integral_dirac,h2z,h3z,mul_one]
    change z^2 = (1-a)*z + a*z^3
    unfold a
    field_simp
    ring
  · have he : ¬ ∃ b : ℝ, 0 < b ∧ ν = Measure.dirac b := by
      rintro ⟨b,_,he⟩
      have hm : ∀ᵐ x ∂ν, x = b := by simp [he,ae_dirac_eq]
      unfold ν lawMix at hm
      rw [ae_add_measure_iff,Measure.ae_ennreal_smul_measure_iff
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr hb)).ne',
        Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr ha).ne',
        ae_dirac_eq,ae_dirac_eq] at hm
      change (1:ℝ) = b ∧ (3:ℝ) = b at hm
      linarith
    have hd : ∃ b : ℝ, 0 < b ∧ Measure.dirac (2:ℝ) = Measure.dirac b := ⟨2,by norm_num,rfl⟩
    simp [constantRate,he,hd]

/-- `prop:boundary` The identified indicator fails continuity along mixtures without supplied moments. -/
theorem constant_rate_discontinuous (fin : Bool) :
    ¬ mixtureContinuous (lawClass 0 fin none) constantRate := by
  intro hh
  obtain ⟨g,hg⟩ := (statistic_identified_iff 0 fin none (by simp) constantRate hh).mp
    (constant_rate_identified 0 fin none)
  obtain ⟨μ,hm,ν,hn,he,hne⟩ := constant_rate_witness fin
  exact hne (by rw [hg μ hm,hg ν hn,he])

end RateMoment
