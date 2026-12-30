module

public import RateMoment.Level

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open MeasureTheory Set Filter Topology

variable {d : ℕ} {M c u x : ℝ} {μ ν : Measure ℝ}

theorem same_mix_data (hm : μ ∈ lawClass d true (some M))
    (hn : ν ∈ lawClass d true (some M)) (hu : 2 < u)
    (he : ∀ k ≤ d, lawMoment μ k = lawMoment ν k)
    (hp : lawTripod μ u = lawTripod ν u) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (∀ k ≤ d, lawMoment μ k = lawMoment (lawMix μ ν a) k) ∧
      lawTripod μ u = lawTripod (lawMix μ ν a) u := by
  constructor
  · intro k hk
    rw [lawMoment_mix hm.1 hn.1 ha k hk, he k hk]
    ring
  · apply (law_tripod_iff hm.1 (lawMix_mem hm hn ha).1 hu hu).mpr
    intro j
    rw [lawLaplace_mix hm.1 hn.1 ha (nodes_positive hu j).le,
      (law_tripod_iff hm.1 hn.1 hu hu).mp hp j]
    ring

theorem level_witness (d : ℕ) (hM : 1 < M) (hc : 0 < c) (hc' : c < 1)
    (hu : 2 < u) :
    ∃ μ ∈ lawClass d true (some M), ∃ ν ∈ lawClass d true (some M),
      (∀ k ≤ d, lawMoment μ k = lawMoment ν k) ∧
      lawTripod μ u = lawTripod ν u ∧
      ∃ x : ℝ, 0 < x ∧ x ∉ range (nodes u) ∧ lawLaplace μ x < c ∧ lawLaplace ν x = c := by
  obtain ⟨s,hs,ho,hl,hr⟩ := level_interior hM hc hc' u
  obtain ⟨ρ,hρ,η,hη,hm,hv,hd⟩ := separating_pair d (some M)
    (fun B h => (Option.some.inj h) ▸ hM) hu hs ho
  obtain ⟨ζ,hζ,a,ha,he⟩ := target_mixture hη hM hs hl hr
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1,ha.2.le⟩
  have hp := lawMix_mem hρ hζ ha'
  have hq := lawMix_mem hη hζ ha'
  refine ⟨_,hp,_,hq,?_,?_,s,hs,ho,?_,he⟩
  · intro k hk
    rw [lawMoment_mix hρ.1 hζ.1 ha' k hk,lawMoment_mix hη.1 hζ.1 ha' k hk,hm k hk]
  · apply (law_tripod_iff hp.1 hq.1 hu hu).mpr
    intro j
    have hj := (nodes_positive hu j).le
    rw [lawLaplace_mix hρ.1 hζ.1 ha' hj,lawLaplace_mix hη.1 hζ.1 ha' hj,hv j]
  · rw [← he,lawLaplace_mix hρ.1 hζ.1 ha' hs.le,lawLaplace_mix hη.1 hζ.1 ha' hs.le]
    exact add_lt_add_left (mul_lt_mul_of_pos_left hd (sub_pos.mpr ha.2)) _

/-- `thm:level` A fixed table and edge allow an interval of inverse arguments at any prescribed level. -/
theorem inverse_level_interval (d : ℕ) {M c u : ℝ} (hM : 1 < M) (hc : 0 < c)
    (hc' : c < 1) (hu : 2 < u) :
    ∃ μ ∈ lawClass d true (some M), ∃ s t : ℝ, 0 < s ∧ s < t ∧ lawLaplace μ s = c ∧
      ∀ y ∈ Icc s t, ∃ ν ∈ lawClass d true (some M),
        (∀ k ≤ d, lawMoment μ k = lawMoment ν k) ∧ lawTripod μ u = lawTripod ν u ∧
        lawLaplace ν y = c := by
  obtain ⟨μ,hm,ν,hn,he,hp,t,ht,_,hl,hr⟩ := level_witness d hM hc hc' hu
  have h0 : lawLaplace μ 0 = 1 := by
    let := hm.1.1
    simp [lawLaplace]
  obtain ⟨s,hs,hsc⟩ := intermediate_value_Icc' ht.le (finite_laplace_continuous hm).continuousOn
    (show c ∈ Icc (lawLaplace μ t) (lawLaplace μ 0) from ⟨hl.le,h0.symm ▸ hc'.le⟩)
  have hs' : 0 < s := hs.1.lt_of_ne (fun h => hc'.ne (hsc.symm.trans (h ▸ h0)))
  have hst : s < t := hs.2.lt_of_ne (fun h => hl.ne ((congrArg _ h.symm).trans hsc))
  refine ⟨μ,hm,s,t,hs',hst,hsc,?_⟩
  intro y hy
  have hy' : 0 ≤ y := hs.1.trans hy.1
  have hlo : lawLaplace μ y ≤ c :=
    ((law_laplace_strict hm.1).antitoneOn hs.1 hy' hy.1).trans_eq hsc
  have hhi : c ≤ lawLaplace ν y :=
    hr.symm.trans_le ((law_laplace_strict hn.1).antitoneOn hy' ht.le hy.2)
  let f := fun a => (1-a)*lawLaplace μ y + a*lawLaplace ν y
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨a,ha,hac⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hf.continuousOn
    (show c ∈ Icc (f 0) (f 1) by simpa [f] using And.intro hlo hhi)
  obtain ⟨hk,hp'⟩ := same_mix_data hm hn hu he hp ha
  exact ⟨_,lawMix_mem hm hn ha,hk,hp',(lawLaplace_mix hm.1 hn.1 ha hy').trans hac⟩

end RateMoment
