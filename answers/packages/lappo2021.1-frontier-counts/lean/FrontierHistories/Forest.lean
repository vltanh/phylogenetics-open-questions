import FrontierHistories.Prefix
import FrontierHistories.ForestDefs

namespace FrontierHistories

namespace Forest

theorem slotsCard (a b : ℕ) :
    Nat.card (Slots a b) = (a + b).choose a := by
  classical
  let e : Slots a b ≃ ↥((Finset.univ : Finset (Fin (a + b))).powersetCard a) :=
    Equiv.subtypeEquivRight (fun s => by simp [Finset.mem_powersetCard])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem count_join (l r : Forest) :
    (join l r).count = (l.size + r.size).choose l.size * l.count * r.count := by
  rw [show (join l r).count = Nat.card (join l r).Schedule from Nat.card_eq_fintype_card.symm]
  change Nat.card (Slots l.size r.size × l.Schedule × r.Schedule) = _
  rw [Nat.card_prod, Nat.card_prod, slotsCard, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  simp only [count, Nat.mul_assoc]

theorem hook_positive (f : Forest) : 0 < f.hookProduct := by
  induction f with
  | empty => simp [hookProduct]
  | root f ih => exact Nat.mul_pos (Nat.succ_pos _) ih
  | join l r ihl ihr => exact Nat.mul_pos ihl ihr

theorem hook_count (f : Forest) : f.count * f.hookProduct = f.size.factorial := by
  induction f with
  | empty =>
    simp only [count, hookProduct, size, Nat.factorial_zero, Nat.mul_one]
    letI : Unique (Schedule empty) := inferInstanceAs (Unique Unit)
    exact Fintype.card_unique
  | root f ih =>
    change f.count * ((f.size + 1) * f.hookProduct) = (f.size + 1).factorial
    rw [Nat.mul_left_comm, ih, Nat.factorial_succ]
  | join l r ihl ihr =>
    rw [count_join]
    change ((l.size + r.size).choose l.size * l.count * r.count) *
      (l.hookProduct * r.hookProduct) = (l.size + r.size).factorial
    calc
      _ = (l.size + r.size).choose l.size * (l.count * l.hookProduct) *
          (r.count * r.hookProduct) := by ring
      _ = _ := by
        rw [ihl, ihr]
        simpa using Nat.choose_mul_factorial_mul_factorial (show l.size ≤ l.size + r.size by omega)

theorem count_formula (f : Forest) : f.count = f.size.factorial / f.hookProduct := by
  rw [← hook_count, Nat.mul_div_cancel _ (hook_positive f)]

end Forest

variable {α : Type*} [PartialOrder α] [DecidableEq α]
variable {events completed : Finset α}

/-- Apply the two forest schedule formulas at the chosen frontier. The
forest schedules describe the induced orders on the completed and remaining
gene-tree events, respectively. -/
theorem through_forest_formula (ideal : IsCompleted events completed) (preForest postForest : Forest)
    (pre : History completed ≃ preForest.Schedule)
    (post : History (events \ completed) ≃ postForest.Schedule) :
    Nat.card (Through events completed) =
        (preForest.size.factorial / preForest.hookProduct) *
        (postForest.size.factorial / postForest.hookProduct) := by
  rw [count_through ideal, Nat.card_congr pre, Nat.card_congr post]
  rw [← preForest.count_formula, ← postForest.count_formula]
  simp only [Forest.count, Nat.card_eq_fintype_card]

end FrontierHistories
