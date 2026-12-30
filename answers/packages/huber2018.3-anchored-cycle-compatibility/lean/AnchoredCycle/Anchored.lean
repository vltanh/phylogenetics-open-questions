module

public import AnchoredCycle.Repair

@[expose] public section

namespace AnchoredCycle.Sparse

open Finset
variable {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ} {s : Color → α → α}
  {F : Finset α} {a b c : α}

theorem unique_middle {a b c x y z : ℚ} (hm : middle a b c) (hn : middle x y z)
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c)
    (hz : z = a ∨ z = b ∨ z = c) : y = b := by
  have aux (u v w : ℚ) (h : middle u v w) : min u w < v ∧ v < max u w := by
    rcases h with h | h
    · exact ⟨lt_of_le_of_lt (min_le_left _ _) h.1, lt_of_lt_of_le h.2 (le_max_right _ _)⟩
    · exact ⟨lt_of_le_of_lt (min_le_right _ _) h.1, lt_of_lt_of_le h.2 (le_max_left _ _)⟩
  have hs (i : ℚ) (hi : i = a ∨ i = b ∨ i = c) : min a c ≤ i ∧ i ≤ max a c := by
    rcases hi with rfl | rfl | rfl
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨(aux _ _ _ hm).1.le, (aux _ _ _ hm).2.le⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hl := lt_of_le_of_lt (le_min (hs _ hx).1 (hs _ hz).1) (aux _ _ _ hn).1
  have hu := lt_of_lt_of_le (aux _ _ _ hn).2 (max_le (hs _ hx).2 (hs _ hz).2)
  rcases hy with rfl | h | rfl
  · rcases le_total y c with hc | hc
    · simp [min_eq_left hc] at hl
    · simp [max_eq_left hc] at hu
  · exact h
  · rcases le_total a y with hc | hc
    · simp [max_eq_right hc] at hu
    · simp [min_eq_right hc] at hl

theorem avoid_anchored (hs : Safe (2*d) s) (hc : F.card ≤ d)
    (hq : ¬ Stated s F a b c) :
    ∃ f : α → ℚ, Function.Injective f ∧ Fits s F f ∧ ¬ middle (f a) (f b) (f c) := by
  let Q : Finset α := {a,b,c}
  have hcard : Q.card ≤ 3 := by
    rw [show Q = [a,b,c].toFinset from by simp [Q]]
    exact List.toFinset_card_le _
  apply protect hs hc Q
  · intro f g h he
    rwa [he a (by simp [Q]), he b (by simp [Q]), he c (by simp [Q])]
  intro S hS hp
  cases S.eq_empty_or_nonempty with
  | inl he =>
    subst S
    obtain ⟨f,hf,h⟩ := outside (α := α)
    let g := Function.update f b 0
    have hi : Function.Injective g := by
      apply update_injective hf
      intro hx
      obtain ⟨y,_,hy⟩ := mem_image.mp hx
      have h' := h y
      rw [hy] at h'
      norm_num at h'
    have hn (x : α) : 0 ≤ g x := by
      by_cases hb : x = b
      · simp [g,hb]
      · simpa [g,hb] using le_trans (show (0:ℚ) ≤ 10 by norm_num) (h x)
    refine ⟨g,hi,by simp [Fits],?_⟩
    rw [middle, show g b = 0 from Function.update_self _ _ _]
    exact fun hh => hh.elim (fun h' => (hn a).not_gt h'.1) (fun h' => (hn c).not_gt h'.1)
  | inr hn =>
    have hc' := (card_le_card hS).trans hc
    have hl := private_lower hs hn hc'
    have hb := card_le_card hp
    obtain ⟨i, rfl⟩ := card_eq_one.mp (show S.card = 1 by have := card_pos.mpr hn; omega)
    have hi : i ∈ F := hS (mem_singleton_self _)
    have hsub : block s i ⊆ Q := by
      intro x hx
      exact hp (private_iff.mpr ⟨i, by simp, hx, by simp⟩)
    have he := eq_of_subset_of_card_le hsub (hcard.trans (block_size hs (by simp at hc'; omega) i).ge)
    obtain ⟨f,hf,h⟩ := local_fit hs hc'
    refine ⟨f,hf,h,?_⟩
    intro hm
    apply hq
    refine ⟨i, hi, hf (unique_middle hm (h i (by simp)) ?_ ?_ ?_), he⟩
    all_goals
      have hm' (j : Color) : f (s j i) = f a ∨ f (s j i) = f b ∨ f (s j i) = f c := by
        have hh : s j i ∈ Q := hsub (mem_block.mpr ⟨j,rfl⟩)
        simpa [Q, hf.eq_iff] using hh
      apply hm'

/-- `lem:anchor` Every forced anchored cycle is a premise. -/
theorem anchored_consequence (hs : Safe (2*d) s) (hc : F.card ≤ d)
    (h : ∀ l, Reads s F l → Between l ⟨a,b,c⟩) : Stated s F a b c := by
  by_contra hq
  obtain ⟨f,hf,he,hn⟩ := avoid_anchored hs hc hq
  obtain ⟨l,hl,hb⟩ := order_of_fit hf he
  exact hn ((hb _ _ _).mp (h l hl))

end AnchoredCycle.Sparse
