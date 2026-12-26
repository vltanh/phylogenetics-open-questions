import EpisodeMaps.Defs

namespace EpisodeMaps

-- Proposition 9(a). Forced anchors make every location occupied.
theorem anchored_surjective {A : Type*} {n : ℕ} (f : AnchoredMap A n) :
    Function.Surjective f.1 := by
  intro a
  exact ⟨Sum.inl a, f.2 a⟩

-- Proposition 9(b). The number of optimal independent-event maps can be k^n.
theorem anchored_map_count {A : Type*} [Fintype A] [DecidableEq A] (n : ℕ) :
    Fintype.card (AnchoredMap A n) = Fintype.card A ^ n := by
  rw [← Fintype.card_congr (anchorMapEquiv (A := A) (n := n))]
  simp

-- Proposition 9(c). In the independent-event model, the score is occupied sites.
theorem anchored_occupied_count {A : Type*} [Fintype A] [DecidableEq A]
    {n : ℕ} (f : AnchoredMap A n) :
    (Finset.univ.image f.1).card = Fintype.card A := by
  have he : Finset.univ.image f.1 = Finset.univ := by
    ext a
    constructor
    · intro _
      exact Finset.mem_univ a
    · intro _
      exact Finset.mem_image.mpr ⟨Sum.inl a, Finset.mem_univ _, f.2 a⟩
  rw [he, Finset.card_univ]

-- Proposition 10. The support of a duplication need not be an interval.
theorem optimal_support_gap (x : Fin 3) : gapCost x ≤ 2 ↔ x = 0 ∨ x = 2 := by
  fin_cases x <;> decide

end EpisodeMaps
