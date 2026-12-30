module

public import RateMoment.PointMass

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open MeasureTheory Set Filter Topology

variable {d : ℕ} {fin : Bool} {cap : Option ℝ} {Y : Type*}

theorem cap_strict (hc : ∀ M : ℝ, cap = some M → 1 ≤ M) (h1 : cap ≠ some 1) :
    ∀ M, cap = some M → 1 < M := by
  intro M he
  apply lt_of_le_of_ne (hc M he)
  intro h
  exact h1 (by rwa [h])

theorem edge_local {h : ℝ → Y} (hc : ∀ M, cap = some M → 1 < M)
    (hid : edgeIdentified d (lawClass d fin cap) h) {u : ℝ} (hu : 2 < u) (he : u ≠ 4) :
    ∀ᶠ t in 𝓝 u, h u = h t := by
  obtain ⟨M,hM,hbound⟩ := cap_with_slack hc
  obtain ⟨ρ,hρ,hρM,_,hl⟩ := tripod_neighborhood d hM hu he
  have hp := positive_supported ρ hρ
  have hr := atomic_lawClass d fin ρ hρ (fun B hb => hρM.le.trans (hbound B hb))
  filter_upwards [hl] with t ht
  obtain ⟨ht,η,hη,hηM,_,_,hm,hh⟩ := ht
  have hq := positive_supported η hη
  have hs := atomic_lawClass d fin η hη (fun B hb => hηM.le.trans (hbound B hb))
  apply hid _ hr _ hs u t hu ht
  · intro k hk
    rw [lawMoment,lawMoment,atomic_average _ _ hp,atomic_average _ _ hq]
    exact hm k hk
  · rwa [atomic_tripod _ _ hp,atomic_tripod _ _ hq]

/-- `thm:edge` Edge statistics are constant on either side of the collision unless the cap is one. -/
theorem edge_identified_iff (d : ℕ) (fin : Bool) (cap : Option ℝ)
    (hc : ∀ M : ℝ, cap = some M → 1 ≤ M) (h : ℝ → Y) :
    edgeIdentified d (lawClass d fin cap) h ↔ cap = some 1 ∨ edgeClasses h := by
  constructor
  · intro hid
    by_cases h1 : cap = some 1
    · exact Or.inl h1
    right
    have hl {x : ℝ} := edge_local (cap_strict hc h1) hid (u := x)
    constructor
    · intro u hu
      apply chain_eq h isPreconnected_Ioo _ hu (by norm_num : (3:ℝ) ∈ Ioo 2 4)
      exact fun x hx => (hl hx.1 hx.2.ne).filter_mono nhdsWithin_le_nhds
    · intro u hu
      apply chain_eq h isPreconnected_Ioi _ hu (by norm_num : (6:ℝ) ∈ Ioi 4)
      intro x hx
      exact (hl (lt_trans (by norm_num : (2:ℝ) < 4) hx) (ne_of_gt hx)).filter_mono
        nhdsWithin_le_nhds
  · intro hor μ hm ν hn u t hu ht _ heq
    rcases hor with h1 | ⟨hleft,hright⟩
    · subst cap
      exact congrArg h (point_mass_recovery hm.1 hn.1 hu ht (cap_one_dirac hm) heq).2
    obtain ⟨hlt,he,hgt⟩ := law_clock_comparison hm.1 hn.1 hu ht heq
    rcases lt_trichotomy u 4 with h' | h' | h'
    · exact (hleft u ⟨hu,h'⟩).trans (hleft t ⟨ht,hlt.mp h'⟩).symm
    · exact congrArg h (h'.trans (he.mp h').symm)
    · exact (hright u h').trans (hright t (hgt.mp h')).symm

end RateMoment
