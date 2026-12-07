module

public import FrontierHistories.FrontsDefs

@[expose] public section

namespace FrontierHistories

open GeneTree

theorem full_front_count (t : GeneTree) : Nat.card t.totalChoices = t.frontCount := by
  induction t with
  | leaf x => simp [totalChoices, frontCount]
  | node l r hl hr =>
    have hleft : Fintype.card l.totalChoices = l.frontCount := by simpa using hl
    have hright : Fintype.card r.totalChoices = r.frontCount := by simpa using hr
    simp [totalChoices, frontCount, hleft, hright]

theorem pure_clade_factorization (side : Finset ℕ) (t : GeneTree) :
    Nat.card (t.sideChoices side) = ((t.maximalPure side).map frontCount).prod := by
  induction t with
  | leaf x =>
    by_cases hx : x ∈ side <;> simp [sideChoices, maximalPure, hx, frontCount]
  | node l r hl hr =>
    by_cases hp : pure side (.node l r)
    · rw [sideChoices, ite_eq_left hp, maximalPure, ite_eq_left hp, full_front_count]
      simp
    · rw [sideChoices, ite_eq_right hp, maximalPure, ite_eq_right hp, Nat.card_prod, hl, hr]
      simp

theorem configuration_count (left right : Finset ℕ) (t : GeneTree) :
    Nat.card (t.sideChoices left × t.sideChoices right) =
      ((t.maximalPure left).map frontCount).prod * ((t.maximalPure right).map frontCount).prod := by
  rw [Nat.card_prod, pure_clade_factorization, pure_clade_factorization]

theorem caterpillar_front_count (n : ℕ) : (caterpillar n).frontCount = n + 1 := by
  induction n with
  | zero => rfl
  | succ n h =>
    simp only [caterpillar, frontCount, one_mul, h]
    omega

end FrontierHistories
