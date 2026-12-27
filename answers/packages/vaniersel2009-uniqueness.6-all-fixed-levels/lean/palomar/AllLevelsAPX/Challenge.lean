module

public import AllLevelsAPX.Defs

public section

namespace AllLevelsAPX

open scoped BigOperators

theorem frame_marker_count (k : ℕ) (positive : 1 ≤ k) :
    (markerSides k).length = if k = 1 then 4 else 5 * k - 2 := by
  sorry

theorem private_label_injective {g h a b : ℕ}
    (equal : privateTaxon g a = privateTaxon h b) : g = h ∧ a = b := by
  sorry

theorem public_private_disjoint (v g s i : ℕ) :
    vertex v ≠ privateTaxon g s ∧ masterX i ≠ privateTaxon g s ∧
      masterZ i ≠ privateTaxon g s := by
  sorry

theorem expander_replication_bound :
    2 ≤ (5 : ℝ) * ((8 - 5 * Real.sqrt 2) / 2) := by
  sorry

theorem outer_charge {m kept broken : ℕ}
    (expansion : ((m - kept : ℕ) : ℝ) * ((8 - 5 * Real.sqrt 2) / 2) ≤ 2 * broken) :
    m - kept ≤ 5 * broken := by
  sorry

theorem affine_optimum_given_transfers (k : ℕ) (D : Digraph) (bounded : Bool)
    (repair : ∀ N : Network, Valid N (support (observations k D bounded)).card k →
      ∃ rank : ℕ → ℕ, Set.InjOn rank (↑(Finset.range D.n) : Set ℕ) ∧
        score N (renumbered (observations k D bounded)) ≤ baseline k D bounded + forward D rank)
    (construct : ∀ rank : ℕ → ℕ, Set.InjOn rank (↑(Finset.range D.n) : Set ℕ) →
      ∃ N : Network, Valid N (support (observations k D bounded)).card k ∧
        score N (renumbered (observations k D bounded)) = baseline k D bounded + forward D rank) :
    targetOpt k (observations k D bounded) = baseline k D bounded + sourceOpt D := by
  sorry

end AllLevelsAPX
