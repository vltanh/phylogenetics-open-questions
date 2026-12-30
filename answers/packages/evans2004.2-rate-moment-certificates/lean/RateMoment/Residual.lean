module

public import RateMoment.TransformPair

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open MeasureTheory Set Filter Topology

variable {μ ν τ : Measure ℝ} {fin : Bool} {Y : Type*}

theorem interior_mixture {z w p q : ℝ} (hl : z^2 < w) (hu : w < z) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∃ ν ∈ lawClass 0 true none,
      lawLaplace ν 4 = (z-e*p)/(1-e) ∧ lawLaplace ν 8 = (w-e*q)/(1-e) := by
  let x := fun e : ℝ => (z-e*p)/(1-e)
  let y := fun e : ℝ => (w-e*q)/(1-e)
  have hx : ContinuousAt x 0 := by unfold x; fun_prop (disch := norm_num)
  have hy : ContinuousAt y 0 := by unfold y; fun_prop (disch := norm_num)
  have h1 : ∀ᶠ e in 𝓝 (0 : ℝ), x e ^ 2 < y e :=
    (hx.pow 2).eventually_lt hy (by simpa [x,y] using hl)
  have h2 : ∀ᶠ e in 𝓝 (0 : ℝ), y e < x e :=
    hy.eventually_lt hx (by simpa [x,y] using hu)
  filter_upwards [h1,h2] with e h k
  exact realize_transform_pair h k

theorem moment_zero_agrees (hm : admissible 0 μ) (hn : admissible 0 ν) :
    ∀ k ≤ 0, lawMoment μ k = lawMoment ν k := by
  let := hm.1
  let := hn.1
  intro k hk
  rw [Nat.eq_zero_of_le_zero hk]
  simp [lawMoment]

theorem residual_identification (hm : μ ∈ lawClass 0 fin none) (hn : ν ∈ lawClass 0 fin none)
    (ht : τ ∈ lawClass 0 fin none) {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1)
    (h4 : lawLaplace ν 4 = (lawLaplace μ 4-e*lawLaplace τ 4)/(1-e))
    (h8 : lawLaplace ν 8 = (lawLaplace μ 8-e*lawLaplace τ 8)/(1-e))
    {H : Measure ℝ → Y} (hid : statisticIdentified 0 (lawClass 0 fin none) H) :
    H μ = H (lawMix ν τ e) := by
  have he' : e ∈ Icc (0 : ℝ) 1 := ⟨he.1.le,he.2.le⟩
  have hr := lawMix_mem hn ht he'
  have hd := (sub_pos.mpr he.2).ne'
  have h4' : lawLaplace (lawMix ν τ e) 4 = lawLaplace μ 4 := by
    rw [lawLaplace_mix hn.1 ht.1 he' (by norm_num : (0:ℝ) ≤ 4),h4,mul_div_cancel₀ _ hd]
    ring
  have h8' : lawLaplace (lawMix ν τ e) 8 = lawLaplace μ 8 := by
    rw [lawLaplace_mix hn.1 ht.1 he' (by norm_num : (0:ℝ) ≤ 8),h8,mul_div_cancel₀ _ hd]
    ring
  have hu : 2 < (4 : ℝ) := by norm_num
  apply hid _ hm _ hr 4 4 hu hu (moment_zero_agrees hm.1 hr.1)
  apply (law_tripod_iff hm.1 hr.1 hu hu).mpr
  intro j
  fin_cases j <;> norm_num [nodes] <;> first | exact h4'.symm | exact h8'.symm

theorem nonconstant_identification (hm : μ ∈ lawClass 0 fin none)
    (hn : ν ∈ lawClass 0 fin none) (hm0 : constantRate μ = 0) (hn0 : constantRate ν = 0)
    (h4 : lawLaplace μ 4 = lawLaplace ν 4)
    {H : Measure ℝ → Y} (hid : statisticIdentified 0 (lawClass 0 fin none) H) :
    H μ = H ν := by
  obtain ⟨τ,hτ,ht⟩ := smoothed_identification (Y := Y) 0 fin none (by simp)
  have ht' : τ ∈ lawClass 0 fin none := finite_lawClass hτ
  obtain ⟨h1,h2⟩ := strict_transform_pair hm.1 hm0
  obtain ⟨h3,h4'⟩ := strict_transform_pair hn.1 hn0
  have hμ := interior_mixture (p := lawLaplace τ 4) (q := lawLaplace τ 8) h1 h2
  have hν := interior_mixture (p := lawLaplace τ 4) (q := lawLaplace τ 8) h3 h4'
  have hp : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
  obtain ⟨e,he,⟨α,ha,ha4,ha8⟩,β,hb,hb4,hb8⟩ :=
    (hp.and ((hμ.and hν).filter_mono nhdsWithin_le_nhds)).exists
  have ha' : α ∈ lawClass 0 fin none := finite_lawClass ha
  have hb' : β ∈ lawClass 0 fin none := finite_lawClass hb
  have hs : lawSummary 0 α = lawSummary 0 β :=
    summary_iff.mpr ⟨moment_zero_agrees ha.1 hb.1,by rw [ha4,hb4,h4]⟩
  exact (residual_identification hm ha' ht' he ha4 ha8 hid).trans
    ((ht _ ha' _ hb' hs e ⟨he.1,he.2.le⟩ H hid).trans
      (residual_identification hn hb' ht' he hb4 hb8 hid).symm)

end RateMoment
