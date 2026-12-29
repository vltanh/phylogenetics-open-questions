module
public import AllLevelsAPX.SourceDefs

public section
namespace AllLevelsAPX
open Finset

theorem frame_marker_count (k : ℕ) (positive : 1 ≤ k) :
    (markerSides k).length = if k = 1 then 4 else 5 * k - 2 := by
  by_cases one : k = 1
  · subst k
    decide
  · have level : ¬ k ≤ 1 := by omega
    simp [markerSides, generator, one, level, List.length_flatMap]
    omega

theorem private_label_injective {g h a b : ℕ}
    (equal : privateTaxon g a = privateTaxon h b) : g = h ∧ a = b := by
  unfold privateTaxon at equal
  have equalPairs : Nat.pair g a = Nat.pair h b := by omega
  exact Nat.pair_eq_pair.mp equalPairs

theorem public_private_disjoint (v g s i : ℕ) :
    vertex v ≠ privateTaxon g s ∧ masterX i ≠ privateTaxon g s ∧
      masterZ i ≠ privateTaxon g s := by
  unfold vertex masterX masterZ privateTaxon
  omega

theorem expander_replication_bound :
    2 ≤ (5 : ℝ) * ((8 - 5 * Real.sqrt 2) / 2) := by
  have square := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have sign := Real.sqrt_nonneg (2 : ℝ)
  nlinarith

theorem outer_charge {m kept broken : ℕ}
    (expansion : ((m - kept : ℕ) : ℝ) * ((8 - 5 * Real.sqrt 2) / 2) ≤ 2 * broken) :
    m - kept ≤ 5 * broken := by
  have enough := expander_replication_bound
  have estimate := mul_le_mul_of_nonneg_left enough (by positivity : (0 : ℝ) ≤ (m-kept : ℕ))
  have charge : ((m - kept : ℕ) : ℝ) ≤ (5 * broken : ℝ) := by nlinarith
  exact_mod_cast charge

theorem affine_optimum_given_transfers (k : ℕ) (D : Digraph) (bounded : Bool)
    (repair : ∀ N : Network, Valid N (support (observations k D bounded)).card k →
      ∃ rank : ℕ → ℕ, Set.InjOn rank (↑(Finset.range D.n) : Set ℕ) ∧
        score N (renumbered (observations k D bounded)) ≤ baseline k D bounded + forward D rank)
    (construct : ∀ rank : ℕ → ℕ, Set.InjOn rank (↑(Finset.range D.n) : Set ℕ) →
      ∃ N : Network, Valid N (support (observations k D bounded)).card k ∧
        score N (renumbered (observations k D bounded)) = baseline k D bounded + forward D rank) :
    targetOpt k (observations k D bounded) = baseline k D bounded + sourceOpt D := by
  classical
  let feasible := {v | ∃ rank : ℕ → ℕ, Set.InjOn rank (↑(Finset.range D.n) : Set ℕ) ∧ forward D rank = v}
  have inhabited : feasible.Nonempty := ⟨forward D id, id, fun _ _ _ _ eq => eq, rfl⟩
  have bound : BddAbove feasible := by
    refine ⟨D.A.length, ?_⟩
    rintro _ ⟨rank, _, rfl⟩
    exact List.length_filter_le _ _
  have optimal : sourceOpt D ∈ feasible := Nat.sSup_mem inhabited bound
  obtain ⟨rank, injective, optimum⟩ := optimal
  obtain ⟨N, valid, scoreEq⟩ := construct rank injective
  let target := {v | ∃ N, Valid N (support (observations k D bounded)).card k ∧
    score N (renumbered (observations k D bounded)) = v}
  have targetBound : BddAbove target := by
    refine ⟨(renumbered (observations k D bounded)).card, ?_⟩
    rintro _ ⟨network, _, rfl⟩
    exact Finset.card_filter_le _ _
  have witnessed : baseline k D bounded + sourceOpt D ∈ target := ⟨N, valid, scoreEq.trans (congrArg _ optimum)⟩
  apply le_antisymm
  · show sSup target ≤ baseline k D bounded + sourceOpt D
    apply csSup_le ⟨_, witnessed⟩
    rintro _ ⟨network, legal, rfl⟩
    obtain ⟨rank', injective', comparison⟩ := repair network legal
    have inner : forward D rank' ∈ feasible := ⟨rank', injective', rfl⟩
    exact comparison.trans (Nat.add_le_add_left (le_csSup bound inner) _)
  · exact le_csSup targetBound witnessed

end AllLevelsAPX
