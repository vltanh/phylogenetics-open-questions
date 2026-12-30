module

public import RankedForests.Coverage
public import RankedForests.Transport

@[expose] public section
namespace RankedForests

theorem five_pair_criterion (s t : Ranking) (x y : ℕ → ℝ)
    (hs : s ∈ rankings 5) (ht : t ∈ rankings 5)
    (hx : ValidParameters 5 x) (hy : ValidParameters 5 y) :
    WickedPair 5 s t x y ↔ equivalent s t ∧ 0 < margin x ∧ 0 < margin y := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := normalize_rank s hs
    obtain ⟨h1, h2, h3⟩ := (canonical_iff _ _ _ _ hw hx hy).mp
      ((relabel_wicked w s t x y hs ht).mpr h)
    exact ⟨⟨w, h1, h2⟩, h3⟩
  · rintro ⟨⟨w, h1, h2⟩, h3⟩
    apply (relabel_wicked w s t x y hs ht).mp
    rw [h1, h2]
    exact (pair_region x y hx hy).mpr h3

theorem unique_partner (s t u : Ranking) (x y z : ℕ → ℝ)
    (ht : WickedPair 5 s t x y) (hu : WickedPair 5 s u x z) : t = u := by
  obtain ⟨w, hw⟩ := normalize_rank s ht.1
  apply relabel_injective w t u ht.2.1 hu.2.1
  exact partner_unique _ _ _ x y z hw
    ((relabel_wicked w s t x y ht.1 ht.2.1).mpr ht)
    ((relabel_wicked w s u x z hu.1 hu.2.1).mpr hu)

theorem forest_bound (W : Finset Ranking) (x : Ranking → ℕ → ℝ)
    (hw : ∀ s ∈ W, ∀ t ∈ W, s ≠ t → WickedPair 5 s t (x s) (x t)) :
    W.card ≤ 2 := by
  rcases W.eq_empty_or_nonempty with h | ⟨s, hs⟩
  · simp [h]
  rw [← Finset.card_erase_add_one hs]
  have he : (W.erase s).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro t ht u hu
    obtain ⟨nt, it⟩ := Finset.mem_erase.mp ht
    obtain ⟨nu, iu⟩ := Finset.mem_erase.mp hu
    exact unique_partner _ _ _ _ _ _ (hw _ hs _ it nt.symm) (hw _ hs _ iu nu.symm)
  omega

theorem forest_attains :
    ∃ W : Finset Ranking, W.card = 2 ∧ ∀ s ∈ W, ∀ t ∈ W, s ≠ t →
      WickedPair 5 s t witnessParameters witnessParameters := by
  have h := five_wicked
  have h' : WickedPair 5 rightTree leftTree witnessParameters witnessParameters :=
    ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2, h.2.2.2.2.2.1⟩
  refine ⟨{leftTree, rightTree}, by decide +kernel, ?_⟩
  intro s hs t ht ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact (ne rfl).elim
  · exact h
  · exact h'
  · exact (ne rfl).elim

end RankedForests
