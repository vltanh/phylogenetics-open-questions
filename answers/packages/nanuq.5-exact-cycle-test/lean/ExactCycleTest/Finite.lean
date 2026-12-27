module

public import ExactCycleTest.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

theorem finite_composite_size {X : Type*} [Fintype X]
    (p : Law X) (score u : X → ℝ) (alpha : ℝ) (ha : 0 ≤ alpha)
    (hu : ∀ x, tail p score (score x) ≤ u x) :
    weightedReject alpha u p ≤ alpha := by
  let A := Finset.univ.filter fun x => u x ≤ alpha
  by_cases hA : A.Nonempty
  · obtain ⟨z, hz, hm⟩ := A.exists_max_image score hA
    refine le_trans ?_ ((hu z).trans (Finset.mem_filter.mp hz).2)
    unfold weightedReject tail
    apply Finset.sum_le_sum
    intro x _
    split
    · rename_i hx
      rw [ite_eq_left (hm x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))]
    · split
      · exact p.nonneg x
      · exact le_rfl
  · have he : ∀ x, ¬u x ≤ alpha :=
      fun x hx => hA ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    simpa [weightedReject, he] using ha

theorem sublevel_no_gap (f : ℕ → ℝ) (n u v w : ℕ) (s : ℝ)
    (hconvex : ∀ i j, i ≤ j → j < n → f (i + 1) - f i ≤ f (j + 1) - f j)
    (hu : u ≤ v) (hv : v ≤ w) (hw : w ≤ n)
    (hleft : f u < s) (hright : f w < s) : f v < s := by
  by_contra! hb
  have huv : u < v := lt_of_le_of_ne hu (by rintro rfl; linarith)
  have hvw : v < w := lt_of_le_of_ne hv (by rintro rfl; linarith)
  have ex : ∃ i, u ≤ i ∧ i < v ∧ 0 < f (i+1) - f i := by
    by_contra! h
    have aux : ∀ j, u ≤ j → j ≤ v → f j ≤ f u := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j hj ih =>
        intro hjv
        linarith [ih (by omega), h j hj (by omega)]
    linarith [aux v hu le_rfl]
  obtain ⟨i, _, hiv, hi⟩ := ex
  have aux : ∀ j, v ≤ j → j ≤ w → f v ≤ f j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih =>
      intro hjw
      linarith [ih (by omega), hconvex i j (by omega) (by omega)]
  linarith [aux w hv le_rfl]

end ExactCycleTest
