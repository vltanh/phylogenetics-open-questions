module

public import SubnetworkRepair.Merger

set_option autoImplicit false

@[expose] public section

namespace SubnetworkRepairProof

open SubnetworkRepairDraft

open Finset

theorem joint_provenance {I A N G : Type*} [Fintype I] [DecidableEq I] [DecidableEq A]
    (record : N → I → A) (guide : N → G)
    (legal : I → A → Prop) (valid : ∀ n i, legal i (record n i))
    (ok : N → Finset I → Prop) (monotone : ∀ n C D, C ⊆ D → ok n C → ok n D)
    (active : Finset I) (observed : I → A) (g : G) (n : N) (selected : Finset I) :
    (jointMerger record guide legal valid ok).feasible active observed g n selected ↔
      guide n = g ∧ selected ⊆ kept active (record n) observed ∧ ok n selected := by
  constructor
  · rintro ⟨hg,hs,h⟩
    refine ⟨hg,hs,?_⟩
    by_contra bad
    obtain ⟨i,hi,hnot⟩ := h selected bad
    exact (mem_sdiff.mp hnot).2 hi
  · rintro ⟨hg,hs,h⟩
    refine ⟨hg,hs,fun C bad => ?_⟩
    by_contra hn
    refine bad (monotone n selected C ?_ h)
    intro i hi
    by_contra hnot
    exact hn ⟨i,hi,mem_sdiff.mpr ⟨mem_univ _,hnot⟩⟩

theorem joint_margin {I A N G : Type*} [Fintype I] [DecidableEq I] [DecidableEq A]
    (record : N → I → A) (guide : N → G)
    (legal : I → A → Prop) (valid : ∀ n i, legal i (record n i))
    (ok : N → Finset I → Prop) (active : Finset I)
    (w : I → ℝ) (score : N → ℝ) (B : ℝ) (nonnegative : ∀ i, 0 ≤ w i) :
    (jointMerger record guide legal valid ok).uniform active w score B ↔
      (∀ n C, ¬ok n C → B < weightOn w (active \ C) ∨
        ∃ i ∈ active \ C, ∀ a, legal i a → a = record n i) ∧
      (jointMerger record guide legal valid ok).separated active w B := by
  rw [uniform_repair _ _ _ _ _ nonnegative]
  have h (C : Finset I) : (univ \ C) ∩ active = active \ C := by
    ext i
    simp only [mem_inter,mem_sdiff,mem_univ]
    tauto
  simp only [Merger.reserves,jointMerger,h]

end SubnetworkRepairProof
