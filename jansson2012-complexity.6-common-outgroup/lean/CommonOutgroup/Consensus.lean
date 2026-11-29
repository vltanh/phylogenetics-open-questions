import CommonOutgroup.Counts
import CommonOutgroup.Parity

namespace CommonOutgroup

variable {s : ℕ}

theorem dense_consensus_input (t : Triple (TwoBlocks s)) :
    (OrientedDisplay (canonical (V := TwoBlocks s)) t ∧
      OrientedDisplay (separated s) t) ↔ InputDisplay (denseGraph s) t := by
  constructor
  · intro ht
    rcases t with ⟨x, y, z⟩
    rcases (canonical_display x y z).mp ht.1.2 with ⟨⟨u, rfl⟩, ⟨v, rfl⟩, rfl⟩
    exact ⟨u, v, (separated_some_none u.1 v.1 u.2 v.2).mp ht.2, rfl⟩
  · rintro ⟨x, y, hxy, rfl⟩
    refine ⟨⟨?_, canonical_fits (denseGraph s) x y hxy⟩, ?_⟩
    · simpa only [Option.some.injEq] using (denseGraph s).ne_of_adj hxy
    · exact (separated_some_none x.1 y.1 x.2 y.2).mpr hxy

theorem dense_consensus_feasible (H : Hierarchy (TwoBlocks s)) :
    (∀ t, OrientedDisplay (canonical (V := TwoBlocks s)) t →
      OrientedDisplay (separated s) t → OrientedDisplay H t) ↔
      Fits (denseGraph s) H := by
  constructor
  · intro h x y hxy
    have ht := (dense_consensus_input (s := s) (some x, some y, none)).mpr
      ⟨x, y, hxy, rfl⟩
    exact (h _ ht.1 ht.2).2
  · intro h t ht₀ ht₁
    rcases (dense_consensus_input t).mp ⟨ht₀, ht₁⟩ with ⟨x, y, hxy, rfl⟩
    exact ⟨by simpa only [Option.some.injEq] using (denseGraph s).ne_of_adj hxy,
      h x y hxy⟩

theorem two_tree_consensus_optimum (hs : 2 ≤ s) :
    IsTree (canonical (V := TwoBlocks s)) ∧ IsTree (separated s) ∧
    ∀ H : Hierarchy (TwoBlocks s),
      (∀ t, OrientedDisplay (canonical (V := TwoBlocks s)) t →
        OrientedDisplay (separated s) t → OrientedDisplay H t) →
      score (canonical (V := TwoBlocks s)) ≤ score H := by
  refine ⟨canonical_tree (by simp only [Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]; omega), separated_tree hs, ?_⟩
  intro H hH
  rw [canonical_score]
  exact common_outgroup_lower_bound _ (dense_covered hs) H
    ((dense_consensus_feasible H).mp hH)

end CommonOutgroup
