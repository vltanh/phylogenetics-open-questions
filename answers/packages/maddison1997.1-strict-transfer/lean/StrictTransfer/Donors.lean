module

public import StrictTransfer.MarkDefs

@[expose] public section

namespace StrictTransfer.Proof
open Finset

variable {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k)

theorem origin (v : V) (n : ℕ) :
    location w v n = v ∨ ∃ i : Fin k, i.val < n ∧ location w v n = (w i).2 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    have a : location w v n = v ∨ ∃ i : Fin k, i.val < n+1 ∧ location w v n = (w i).2 :=
      ih.imp_right fun ⟨i,h,e⟩ => ⟨i,Nat.lt_succ_of_lt h,e⟩
    rw [location]
    split
    · rename_i h
      unfold jump
      split
      · exact Or.inr ⟨⟨n,h⟩,Nat.lt_succ_self n,rfl⟩
      · exact a
    · exact a

variable {L : Type*} [Fintype L] (leaf : L → V) [DecidableEq V]

theorem witnesses (hu : Useful w leaf) (pick : Fin k → V)
    (hp : ∀ i, pick i ≤ (w i).2) :
    ∀ i x, Touch w i x → Marked (anchors leaf pick) x := by
  intro i x hx
  have d (j : Fin k) : pick j ∈ anchors leaf pick :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  rcases hx with rfl|rfl
  · obtain ⟨t,ht⟩ := hu i
    rcases origin w (leaf t) i.val with e|⟨j,_,e⟩
    · exact ⟨_, mem_union_left _ (mem_image_of_mem _ (mem_univ t)), e ▸ ht⟩
    · rw [e] at ht
      exact ⟨_,d j,(hp j).trans ht⟩
  · exact ⟨_, d i, hp i⟩

omit [PartialOrder V] [DecidableLE V] in
theorem ghost_budget (pick : Fin k → V) :
    (anchors leaf pick \ univ.image leaf).card ≤ k := by
  have h : anchors leaf pick \ univ.image leaf ⊆ univ.image pick := by
    intro x hx
    exact (mem_union.1 (mem_sdiff.1 hx).1).resolve_left (mem_sdiff.1 hx).2
  exact (card_le_card h).trans (card_image_le.trans (by simp))

end StrictTransfer.Proof
