module

public import SpectralRecovery.Detection

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Kernel History Hybrid MeasureTheory

namespace Dated

variable {E F : Type*} [Fintype E] [Fintype F] (G : Dated E)

theorem split_geometry (t : ℝ) (ht : 0 < t) (ha : t ∈ ages G.birth)
    (c l r : E) (γ ρ : ℝ) (he : G.event t = .split c l r γ ρ) :
    G.Geometry t c l r := by
  have hi := G.inputs t ha ht
  have ho := G.outputs t ha ht
  have hv := G.valid t ha ht
  rw [he] at hi ho hv
  have hc : c ∈ oldEdges G.death t := by rw [← hi]; simp [Event.inputs]
  have hl : l ∈ newEdges G.birth t := by rw [← ho]; simp [Event.outputs]
  have hr : r ∈ newEdges G.birth t := by rw [← ho]; simp [Event.outputs]
  exact ⟨hv.1,(Finset.mem_filter.mp hc).2,(Finset.mem_filter.mp hl).2,
    (Finset.mem_filter.mp hr).2⟩

theorem ordered_decode (t : ℝ) (ht : 0 < t) (ha : t ∈ ages G.birth)
    (c l r : E) (γ ρ : ℝ) (he : G.event t = .split c l r γ ρ) :
    decode (G.records c) (G.records l) (G.records r) t = (γ,ρ) ∧
    decode (G.records c) (G.records r) (G.records l) t = (1-γ,ρ) := by
  obtain ⟨_,hc,hb,hd⟩ := G.split_geometry t ht ha c l r γ ρ he
  obtain ⟨hl,hr,hp⟩ := G.pair_factors t ht ha c l r γ ρ he
  have hv := G.valid t ha ht
  rw [he] at hv
  obtain ⟨_,hγ,hγ',_,_⟩ := hv
  unfold decode
  rw [G.retired c t ht hc, G.newborn l t hb, G.newborn r t hd, hl, hr]
  constructor
  · exact Prod.ext (diagonal_ratio_inverse _ γ ρ hp.ne' hγ.ne' hγ'.ne).1
      (diagonal_ratio_inverse _ γ ρ hp.ne' hγ.ne' hγ'.ne).2
  rw [show rightMass γ ρ = leftMass (1-γ) ρ by unfold rightMass leftMass; ring,
    show leftMass γ ρ = rightMass (1-γ) ρ by unfold rightMass leftMass; ring]
  have h := diagonal_ratio_inverse _ (1-γ) ρ hp.ne' (by linarith) (by linarith)
  exact Prod.ext h.1 h.2

/-- `lem:decode` Incidence and the signed choice of parent order determine the two biological parameters at every split. -/
theorem decode_iff (t : ℝ) (c l r : E) (γ ρ : ℝ) :
    G.HybridAt t c l r γ ρ ↔ G.Geometry t c l r ∧
      decode (G.records c) (G.records l) (G.records r) t = (γ,ρ) := by
  constructor
  · rintro ⟨ha,ht,he | he⟩
    · exact ⟨G.split_geometry t ht ha c l r γ ρ he,(G.ordered_decode t ht ha c l r γ ρ he).1⟩
    obtain ⟨h,hc,hr,hl⟩ := G.split_geometry t ht ha c r l _ _ he
    exact ⟨⟨Ne.symm h,hc,hl,hr⟩,by simpa using (G.ordered_decode t ht ha c r l _ _ he).2⟩
  rintro ⟨⟨hlr,hc,hl,hr⟩,hd⟩
  have ha := G.attached c t hc
  have ht := (G.start c).trans_lt (G.duration c t hc)
  refine ⟨ha,ht,?_⟩
  have hi : c ∈ (G.event t).inputs := by rw [G.inputs t ha ht]; simp [oldEdges,hc]
  have ho : l ∈ (G.event t).outputs := by rw [G.outputs t ha ht]; simp [newEdges,hl]
  have hp : r ∈ (G.event t).outputs := by rw [G.outputs t ha ht]; simp [newEdges,hr]
  cases he : G.event t with
  | join C p =>
      rw [he] at ho hp
      exact (hlr ((Finset.mem_singleton.mp ho).trans (Finset.mem_singleton.mp hp).symm)).elim
  | split x y z a b =>
      rw [he] at hi ho hp
      simp only [Event.inputs, Event.outputs, Finset.mem_singleton, Finset.mem_insert] at hi ho hp
      subst x
      obtain ⟨hf,hb⟩ := G.ordered_decode t ht ha c y z a b he
      rcases ho with h | h <;> rcases hp with g | g
      · exact (hlr (h.trans g.symm)).elim
      · subst y; subst z
        rw [hf] at hd
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hd
        exact Or.inl rfl
      · subst z; subst y
        rw [hb] at hd
        obtain ⟨hγ,rfl⟩ := Prod.mk.inj hd
        right
        rw [show 1-γ = a by linarith]
      exact (hlr (h.trans g.symm)).elim

theorem identify (H : Dated F)
    (hG : Trackable G.records) (hH : Trackable H.records)
    (hs : spectrum G.records = spectrum H.records) : G.Identical H := by
  obtain ⟨h₁,h₂⟩ := tracked_identification _ _ G.record_valid H.record_valid hG hH hs
  choose f h₃ using fun i => (h₁ i).exists
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      exact (h₂ (f j)).unique (by rw [←hij]; exact (h₃ i).symm) (h₃ j).symm
    intro j
    obtain ⟨i,hi,_⟩ := h₂ j
    exact ⟨i,(h₁ i).unique (h₃ i) hi.symm⟩
  let e := Equiv.ofBijective f hbij
  have he (i : E) : G.records i = H.records (e i) := h₃ i
  have hb (i : E) : G.birth i = H.birth (e i) := congrArg ExpEdge.birth (he i)
  have hd (i : E) : G.death i = H.death (e i) := congrArg ExpEdge.death (he i)
  refine ⟨e, (H.source _).mp ((hb _).symm.trans ((G.source _).mpr rfl)),
    (H.terminal _).mp ((hd _).symm.trans ((G.terminal _).mpr rfl)),he,?_,?_⟩
  · intro i j
    rw [hb j, hd i]
  intro t c l r γ ρ
  rw [G.decode_iff,H.decode_iff,Geometry,Geometry,he,he,he,hd,hb,hb]
  simp

/-- `thm:time` The exact distribution from the computed pair hazards fixes the trackable ancestral DAG and its numerical parameters. -/
theorem time_identification (H : Dated F)
    (hG : Trackable G.records) (hH : Trackable H.records)
    (h : ∀ s : Set ℝ, MeasurableSet s →
      (∫ t in s, G.hazard t) = ∫ t in s, H.hazard t) : G.Identical H := by
  apply G.identify H hG hH
  apply (time_iff_spectrum _ _ G.record_valid H.record_valid G.start H.start).mp
  intro s hs
  rw [← integral_congr_ae (ae_restrict_of_ae G.hazard_ae),
    ← integral_congr_ae (ae_restrict_of_ae H.hazard_ae),h s hs]

/-- `cor:block` The fixed linked match-mask law suffices for full trackable DAG identification with a bound on ancestral edges. -/
theorem block_identification (H : Dated F)
    (hG : Trackable G.records) (hH : Trackable H.records)
    (ν : ℝ) (hν : 0 < ν) (B : ℕ) (hp : Fintype.card E ≤ B) (hq : Fintype.card F ≤ B)
    (hz : ∀ w : List Bool, w.length = (2*B-1)*(2*B)-1 →
      maskLaw G.hazard ν w = maskLaw H.hazard ν w) : G.Identical H := by
  apply G.identify H hG hH
  apply (masks_iff_spectrum _ _ G.record_valid H.record_valid G.start H.start
    G.linked H.linked ν hν B hp hq).mp
  intro w hw
  rw [← G.mask_hazard, ← H.mask_hazard, hz w hw]

end Dated

end
end SpectralRecovery
