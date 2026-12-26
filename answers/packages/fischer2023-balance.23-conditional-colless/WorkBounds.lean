import HierarchyMoments
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace ConditionalColless.Subsets
open Finset

/-- Number of pairs (S,A) visited by looping over subsets S of D and then
subsets A of S, before discarding empty daughters and duplicate orientations. -/
def splitCandidates (D : Finset ℕ) : ℕ := ∑ S ∈ D.powerset, S.powerset.card

theorem splitCandidates_eq (D : Finset ℕ) : splitCandidates D = 3^D.card := by
  induction D using Finset.induction_on with
  | empty => simp [splitCandidates]
  | @insert x D hx ih =>
    unfold splitCandidates at *
    rw [sum_powerset_insert hx, card_insert_of_not_mem hx, pow_succ]
    have doubled : (∑ S ∈ D.powerset, (insert x S).powerset.card) =
        (∑ S ∈ D.powerset, S.powerset.card)*2 := by
      rw [sum_mul]
      apply sum_congr rfl
      intro S hS
      simp [card_insert_of_not_mem (not_mem_mono (mem_powerset.mp hS) hx), pow_succ]
    rw [doubled, ih]
    omega

/-- The actual admissible root splits used in both moment updates are a subset of the candidates. -/
theorem splitWork_le (D : Finset ℕ) (K : Finset (Finset ℕ)) :
    (∑ S ∈ D.powerset, (rootSplits K S).card) ≤ 3^D.card := by
  rw [←splitCandidates_eq]
  exact sum_le_sum (fun S _ => card_le_card (filter_subset _ _))

theorem hierarchy_work_le (bs : List Block) :
    (bs.map (fun b => ∑ S ∈ b.children.powerset, (rootSplits ∅ S).card)).sum ≤
      (bs.map (fun b => 3^b.children.card)).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih => exact Nat.add_le_add (splitWork_le _ _) ih

/-- One table entry per subset suffices for scores, subset sizes or subset weights. -/
theorem tableSize (D : Finset ℕ) : D.powerset.card = 2^D.card := card_powerset _

end ConditionalColless.Subsets
