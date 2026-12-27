module

public import LevelTwoMarkers.Defs

@[expose] public section

open scoped BigOperators

namespace LevelTwoMarkers

theorem projection_preserves_arc_concatenation {L : Type}
    (keep : L → Bool) (a b : List L) :
    projectSide keep (a ++ b) = projectSide keep a ++ projectSide keep b := by
  exact List.filter_append a b

theorem omitted_adjacent_swap_is_invisible {L : Type}
    (keep : L → Bool) (before after : List L) (x y : L)
    (missing : keep x = false ∨ keep y = false) :
    projectSide keep (before ++ [x, y] ++ after) =
      projectSide keep (before ++ [y, x] ++ after) := by
  rcases missing with h | h <;> simp [projectSide, List.filter_append, List.filter_cons, h]

theorem all_adjacent_comparisons_fix_permutation {n : ℕ}
    (order : Equiv.Perm (Fin n))
    (compare : ∀ i j : Fin n, i.val + 1 = j.val → order i < order j) :
    order = Equiv.refl (Fin n) := by
  have inc : StrictMono order := by
    cases n with
    | zero => exact fun i => Fin.elim0 i
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact compare i.castSucc i.succ rfl
  have eq : (⇑order) = id := inc.eq_of_range_eq strictMono_id (by
    rw [Set.range_eq_univ.mpr order.surjective, Set.range_id])
  exact Equiv.ext fun i => congrFun eq i

theorem query_cover_requires_pairs {L Q : Type} [DecidableEq L] [Fintype Q]
    (queries : Q → Finset L) (taxa : Finset L) (small : ∀ q, (queries q).card ≤ 4)
    (pairs : ∀ pair ∈ eligiblePairs taxa, ∃ q, pair ∈ eligiblePairs (queries q)) :
    Nat.choose taxa.card 2 ≤ 6 * Fintype.card Q := by
  have cov : eligiblePairs taxa ⊆ Finset.univ.biUnion (fun q => eligiblePairs (queries q)) := by
    intro pair hp
    obtain ⟨q, hq⟩ := pairs pair hp
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hq⟩
  calc
    Nat.choose taxa.card 2 = (eligiblePairs taxa).card := by
      simp [eligiblePairs]
    _ ≤ _ := Finset.card_le_card cov
    _ ≤ ∑ q : Q, (eligiblePairs (queries q)).card := Finset.card_biUnion_le
    _ ≤ ∑ _q : Q, (6 : ℕ) := by
      refine Finset.sum_le_sum fun q _ => ?_
      rw [eligiblePairs, Finset.card_powersetCard]
      exact Nat.choose_le_choose 2 (small q)
    _ = 6 * Fintype.card Q := by simp [Nat.mul_comm]

end LevelTwoMarkers
