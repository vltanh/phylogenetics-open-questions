module

public import SpectralRecovery.Boundaries

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Kernel

namespace Dated

variable {E F : Type*} [Fintype E] [Fintype F] (G : Dated E)

theorem jump_zero (t : ℝ) (ha : t ∉ ages G.birth) :
    jumpMass G.records t = 0 := by
  have hn : t ∉ profileEndpoints G.records := by rwa [G.endpoints]
  rw [jump_mass_formula _ _ (profileRates G.records) (by exact Finset.Subset.refl _)]
  simp [spectrum_outside _ _ _ hn]

theorem join_nonnegative (t : ℝ) (ht : 0 < t) (ha : t ∈ ages G.birth)
    (C : Finset E) (p : E) (he : G.event t = .join C p) :
    0 ≤ jumpMass G.records t := by
  have hn := (evolved_invariants _ _ _ _ (G.evolved_pre t ht)).1
  rw [G.join_jump t ht ha C p he, sub_nonneg]
  exact Finset.sum_le_sum (fun i hi => Finset.single_le_sum (fun j _ => hn i j) hi)

theorem join_positive (hm : G.Mixing) (t : ℝ) (ht : 0 < t) (ha : t ∈ ages G.birth)
    (C : Finset E) (p : E) (he : G.event t = .join C p) :
    0 < jumpMass G.records t ↔ ∃ i ∈ C, ∃ j ∈ C, i ≠ j := by
  have hn := (evolved_invariants _ _ _ _ (G.evolved_pre t ht)).1
  have hs : C ⊆ G.live (G.prev t ht) := by
    simpa [he,Event.inputs] using G.event_ins t ht ha
  rw [G.join_jump t ht ha C p he, sub_pos]
  constructor
  · intro h
    by_contra! h'
    apply h.ne
    apply Finset.sum_congr rfl
    intro i hi
    symm
    apply Finset.sum_eq_single_of_mem _ hi
    intro j hj hne
    exact (hne (h' j hj i hi)).elim
  rintro ⟨i,hi,j,hj,hne⟩
  apply Finset.sum_lt_sum (fun a h => Finset.single_le_sum (fun b _ => hn a b) h)
  refine ⟨i,hi,?_⟩
  rw [← Finset.sum_erase_add C _ hi, lt_add_iff_pos_left]
  exact Finset.sum_pos' (fun b _ => hn i b)
    ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hne,hj⟩,
      G.full_support_pre hm t ht i (hs hi) j (hs hj)⟩

theorem split_negative (t : ℝ) (ht : 0 < t) (ha : t ∈ ages G.birth)
    (c l r : E) (γ ρ : ℝ) (he : G.event t = .split c l r γ ρ) :
    jumpMass G.records t < 0 ↔ ρ < 1 := by
  have hv := G.valid t ha ht
  rw [he] at hv
  obtain ⟨_,hγ,hγ',_,_⟩ := hv
  have hp := (G.pair_factors t ht ha c l r γ ρ he).2.2
  rw [G.split_jump t ht ha c l r γ ρ he, neg_lt_zero, crossMass,
    mul_pos_iff_of_pos_left (mul_pos (by norm_num) hp),
    mul_pos_iff_of_pos_right (sub_pos.mpr hγ'), mul_pos_iff_of_pos_right hγ, sub_pos]

/-- `thm:detection` Negative weighted jumps identify precisely the hybrid ages with noncommon inheritance, even when rates coincide. -/
theorem hybrid_detection (t : ℝ) (ht : 0 < t) :
    jumpMass G.records t < 0 ↔ G.HybridAge t ∧ (G.event t).Mixing := by
  constructor
  · intro h
    have ha : t ∈ ages G.birth := by
      by_contra hn
      exact h.ne (G.jump_zero t hn)
    cases he : G.event t with
    | join C p => exact (h.not_ge (G.join_nonnegative t ht ha C p he)).elim
    | split c l r γ ρ =>
        exact ⟨⟨ha,ht,c,l,r,γ,ρ,he⟩,(G.split_negative t ht ha c l r γ ρ he).mp h⟩
  rintro ⟨⟨ha,_,c,l,r,γ,ρ,he⟩,hm⟩
  rw [he] at hm
  exact (G.split_negative t ht ha c l r γ ρ he).mpr hm

/-- `thm:detection` When every hybrid can separate siblings, positive weighted jumps identify precisely the joins of distinct populations. -/
theorem merge_detection (hm : G.Mixing) (t : ℝ) (ht : 0 < t) :
    0 < jumpMass G.records t ↔ G.MergeAge t := by
  constructor
  · intro h
    have ha : t ∈ ages G.birth := by
      by_contra hn
      exact h.ne' (G.jump_zero t hn)
    cases he : G.event t with
    | join C p => exact ⟨ha,ht,C,p,he,(G.join_positive hm t ht ha C p he).mp h⟩
    | split c l r γ ρ =>
        have hn := (G.hybrid_detection t ht).mpr
          ⟨⟨ha,ht,c,l,r,γ,ρ,he⟩,hm t ha ht⟩
        exact (h.asymm hn).elim
  rintro ⟨ha,_,C,p,he,h⟩
  exact (G.join_positive hm t ht ha C p he).mpr h

theorem same_event_ages (H : Dated F) (hm : G.Mixing) (hn : H.Mixing)
    (hs : spectrum G.records = spectrum H.records) :
    G.HybridAge = H.HybridAge ∧ G.MergeAge = H.MergeAge := by
  have eq := jump_mass_determined _ _ hs
  constructor
  · funext t
    apply propext
    by_cases ht : 0 < t
    · have h1 : G.HybridAge t ↔ jumpMass G.records t < 0 :=
        ⟨fun h => (G.hybrid_detection t ht).mpr ⟨h,hm t h.1 ht⟩,
          fun h => ((G.hybrid_detection t ht).mp h).1⟩
      have h2 : H.HybridAge t ↔ jumpMass H.records t < 0 :=
        ⟨fun h => (H.hybrid_detection t ht).mpr ⟨h,hn t h.1 ht⟩,
          fun h => ((H.hybrid_detection t ht).mp h).1⟩
      rw [h1,h2,eq]
    simp [HybridAge,ht]
  funext t
  apply propext
  by_cases ht : 0 < t
  · rw [← G.merge_detection hm t ht, ← H.merge_detection hn t ht,eq]
  simp [MergeAge,ht]

/-- `cor:block` A bounded linked-block law identifies the ordered hybrid and nonunary join times without any rate separation. -/
theorem mask_event_ages (H : Dated F) (hm : G.Mixing) (hn : H.Mixing)
    (ν : ℝ) (hν : 0 < ν) (B : ℕ) (hp : Fintype.card E ≤ B) (hq : Fintype.card F ≤ B)
    (hz : ∀ w : List Bool, w.length = (2*B-1)*(2*B)-1 →
      maskLaw G.hazard ν w = maskLaw H.hazard ν w) :
    G.HybridAge = H.HybridAge ∧ G.MergeAge = H.MergeAge := by
  apply G.same_event_ages H hm hn
  apply (masks_iff_spectrum G.records H.records G.record_valid H.record_valid
    G.start H.start G.linked H.linked ν hν B hp hq).mp
  intro w hw
  rw [← G.mask_hazard, ← H.mask_hazard, hz w hw]

end Dated

end
end SpectralRecovery
