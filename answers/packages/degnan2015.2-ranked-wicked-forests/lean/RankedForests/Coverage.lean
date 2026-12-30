module

public import RankedForests.Sign

@[expose] public section
namespace RankedForests
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096

private theorem cover0 :
    ∀ t ∈ rankings 5, [24, 6, 25, 31] ≠ t →
      ([24, 6, 25, 31] = leftTree ∧ t = rightTree) ∨
      comparison [24, 6, 25, 31] t ∈ blocks ∨ comparison t [24, 6, 25, 31] ∈ blocks := by
  decide +kernel

private theorem cover1 :
    ∀ t ∈ rankings 5, [24, 3, 7, 31] ≠ t →
      ([24, 3, 7, 31] = leftTree ∧ t = rightTree) ∨
      comparison [24, 3, 7, 31] t ∈ blocks ∨ comparison t [24, 3, 7, 31] ∈ blocks := by
  decide +kernel

private theorem cover2 :
    ∀ t ∈ rankings 5, [24, 6, 30, 31] ≠ t →
      ([24, 6, 30, 31] = leftTree ∧ t = rightTree) ∨
      comparison [24, 6, 30, 31] t ∈ blocks ∨ comparison t [24, 6, 30, 31] ∈ blocks := by
  decide +kernel

private theorem cover3 :
    ∀ t ∈ rankings 5, [24, 28, 3, 31] ≠ t →
      ([24, 28, 3, 31] = leftTree ∧ t = rightTree) ∨
      comparison [24, 28, 3, 31] t ∈ blocks ∨ comparison t [24, 28, 3, 31] ∈ blocks := by
  decide +kernel

private theorem cover4 :
    ∀ t ∈ rankings 5, [24, 28, 30, 31] ≠ t →
      ([24, 28, 30, 31] = leftTree ∧ t = rightTree) ∨
      comparison [24, 28, 30, 31] t ∈ blocks ∨ comparison t [24, 28, 30, 31] ∈ blocks := by
  decide +kernel

private theorem covered (s t : Ranking) (hs : s ∈ canonical) (ht : t ∈ rankings 5)
    (ne : s ≠ t) :
    (s = leftTree ∧ t = rightTree) ∨ comparison s t ∈ blocks ∨ comparison t s ∈ blocks := by
  simp only [canonical, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact cover1 t ht ne
  · exact cover0 t ht ne
  · exact cover2 t ht ne
  · exact cover3 t ht ne
  · exact cover4 t ht ne

theorem canonical_pair (s t : Ranking) (x y : ℕ → ℝ)
    (hs : s ∈ canonical) (h : WickedPair 5 s t x y) : s = leftTree ∧ t = rightTree := by
  obtain ⟨_, ht, ne, hx, hy, hab, hba⟩ := h
  rcases covered s t hs ht ne with h | h | h
  · exact h
  · exact (not_lt_of_ge (blocks_sound _ _ h hx) hab).elim
  · exact (not_lt_of_ge (blocks_sound _ _ h hy) hba).elim

theorem canonical_iff (s t : Ranking) (x y : ℕ → ℝ)
    (hs : s ∈ canonical) (hx : ValidParameters 5 x) (hy : ValidParameters 5 y) :
    WickedPair 5 s t x y ↔ s = leftTree ∧ t = rightTree ∧ 0 < margin x ∧ 0 < margin y := by
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := canonical_pair s t x y hs h
    exact ⟨rfl, rfl, (pair_region x y hx hy).mp h⟩
  · rintro ⟨rfl, rfl, h⟩
    exact (pair_region x y hx hy).mpr h

theorem partner_unique (s t u : Ranking) (x y z : ℕ → ℝ)
    (hs : s ∈ canonical) (ht : WickedPair 5 s t x y) (hu : WickedPair 5 s u x z) :
    t = u := by
  exact (canonical_pair _ _ _ _ hs ht).2.trans (canonical_pair _ _ _ _ hs hu).2.symm

end RankedForests
