module

public import SpectralRecovery.Identification

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Kernel History Sequence MeasureTheory

variable {E F : Type*} [Fintype E] [Fintype F]

namespace Dated

variable (G : Dated E) {ν : ℝ}

theorem scale_age (hν : 0 < ν) (t : ℝ) :
    ν*t ∈ ages (G.scale hν).birth ↔ t ∈ ages G.birth := by
  rw [show (G.scale hν).birth = (fun i => ν * G.birth i) by rfl,scaled_age _ hν,
    mul_div_cancel_left₀ _ hν.ne']

theorem scale_prev (hν : 0 < ν) (t : ℝ) (ht : 0 < t) :
    (G.scale hν).prev (ν*t) (mul_pos hν ht) = ν * G.prev t ht := by
  have ha := (G.scale hν).past_prev (ν*t) (mul_pos hν ht)
  have hb := G.past_prev t ht
  apply le_antisymm
  · rw [mul_comm ν (G.prev t ht), ← div_le_iff₀ hν]
    apply G.prev_le t ht
    · exact (scaled_age _ hν _).mp ha.1
    rw [div_lt_iff₀ hν,mul_comm t]
    exact ha.2
  exact (G.scale hν).prev_le _ _ _ ((G.scale_age hν _).mpr hb.1)
    (mul_lt_mul_of_pos_left hb.2 hν)

theorem scale_survival (hν : 0 < ν) (s t : ℝ) (P : PairState E) :
    survive (G.scale hν).rate (ν*t - ν*s) P = survive G.rate (t-s) P := by
  have h (i : E) : -(G.scale hν).rate i * (ν*t - ν*s) = -G.rate i*(t-s) := by
    change -(G.rate i/ν) * _ = _
    field_simp
  funext i j
  simp only [survive,h]

theorem scale_state (hν : 0 < ν) (t : ℝ) (ht : 0 ≤ t) :
    (G.scale hν).post (ν*t) = G.post t := by
  refine G.chronological_induction (fun u => (G.scale hν).post (ν*u) = G.post u) ?_ ?_ t ht
  · rw [mul_zero,seed,seed]
    rfl
  intro u hu ih
  have he : (G.scale hν).event (ν*u) = G.event u := by
    change G.event (ν*u / ν) = _
    rw [mul_div_cancel_left₀ _ hν.ne']
  rw [advance _ _ (mul_pos hν hu),advance G _ hu, pre, pre,
    G.scale_prev hν u hu, ih,G.scale_survival,step,step,he]
  simp only [G.scale_age]

theorem scale_hazard (hν : 0 < ν) (t : ℝ) :
    (G.scale hν).hazard (ν*t) = G.hazard t / ν := by
  have ht : 0 < ν*t ↔ 0 < t := mul_pos_iff_of_pos_left hν
  unfold hazard
  rw [if_congr ht rfl rfl]
  split
  · rename_i h
    rw [G.scale_state hν t h.le, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    exact div_mul_eq_mul_div _ _ _
  simp

/-- `cor:clock` Mutating the time units preserves the match-mask law. -/
theorem scale_mask (hν : 0 < ν) (w : List Bool) :
    maskLaw (G.scale hν).hazard 1 w = maskLaw G.hazard ν w := by
  let g := fun t => (G.scale hν).hazard t * patternProbability (Real.exp (-1*t)) w
  have eq (x : ℝ) : g (ν*x) =
      (G.hazard x * patternProbability (Real.exp (-ν*x)) w) / ν := by
    unfold g
    rw [G.scale_hazard, div_mul_eq_mul_div,neg_mul,one_mul,neg_mul]
  have h := Measure.integral_comp_mul_left g ν
  simp_rw [eq,integral_div,abs_of_pos (inv_pos.mpr hν),smul_eq_mul,← div_eq_inv_mul] at h
  exact (div_left_inj₀ hν.ne').mp h.symm

theorem scale_mixing (hν : 0 < ν) (hm : G.Mixing) : (G.scale hν).Mixing :=
  fun t ha ht => hm (t/ν) ((scaled_age _ hν _).mp ha) (div_pos ht hν)

end Dated

namespace Dated
variable (G : Dated E) {ν : ℝ}

theorem scale_record (hν : 0 < ν) (i : E) :
    (G.scale hν).records i = rescaledEdge ν (G.records i) := by
  apply ExpEdge.ext
  · rfl
  · rfl
  · rfl
  change G.rate i / ν * (G.scale hν).post (ν*G.birth i) i i *
      Real.exp (G.rate i / ν * (ν*G.birth i)) =
    G.rate i * G.post (G.birth i) i i * Real.exp (G.rate i*G.birth i) / ν
  rw [G.scale_state hν _ (G.start i),
    show G.rate i / ν * (ν*G.birth i) = G.rate i*G.birth i by field_simp]
  field_simp

theorem scale_trackable (hν : 0 < ν) (hG : Trackable G.records) :
    Trackable (G.scale hν).records := by
  have hi (i : E) (u : ℝ) :
      ((G.scale hν).records i).Incident u ↔ (G.records i).Incident (u/ν) := by
    rw [G.scale_record]
    cases hd : (G.records i).death <;>
      simp [ExpEdge.Incident,rescaledEdge,hd,eq_div_iff hν.ne',mul_comm ν]
  have hd (i : E) (u : ℝ) :
      ((G.scale hν).records i).death = some u ↔ (G.records i).death = some (u/ν) := by
    rw [G.scale_record]
    cases h : (G.records i).death <;>
      simp [rescaledEdge,h,eq_div_iff hν.ne',mul_comm ν]
  have ha (i : E) (u : ℝ) :
      ((G.scale hν).records i).Active u ↔ (G.records i).Active (u/ν) := by
    rw [G.scale_record]
    cases h : (G.records i).death <;>
      simp [ExpEdge.Active,rescaledEdge,h,lt_div_iff₀ hν,div_lt_iff₀ hν,mul_comm ν]
  constructor
  · intro i j u hr hu hv
    exact hG.1 i j _ ((div_left_inj₀ hν.ne').mp hr) ((hi i u).mp hu) ((hi j u).mp hv)
  intro i j u hr hm he hl
  rw [G.scale_record hν i, G.scale_record hν j] at hm
  exact hG.2 i j _ ((div_left_inj₀ hν.ne').mp hr) ((div_left_inj₀ hν.ne').mp hm)
    ((hd i u).mp he) ((ha j u).mp hl)

/-- `cor:clock` Competing unknown global clocks leave only the common absolute time unit undetermined in the trackable class. -/
theorem unknown_clock (H : Dated F)
    (hG : Trackable G.records) (hH : Trackable H.records)
    (ν ω : ℝ) (hν : 0 < ν) (hω : 0 < ω) (B : ℕ)
    (hp : Fintype.card E ≤ B) (hq : Fintype.card F ≤ B)
    (hz : ∀ w : List Bool, w.length = (2*B-1)*(2*B)-1 →
      maskLaw G.hazard ν w = maskLaw H.hazard ω w) :
    (G.scale hν).Identical (H.scale hω) := by
  apply (G.scale hν).block_identification (H.scale hω) (G.scale_trackable hν hG)
    (H.scale_trackable hω hH) 1 one_pos B hp hq
  intro w hw
  rw [G.scale_mask,H.scale_mask,hz w hw]

end Dated

end
end SpectralRecovery
