import FrontierHistories.Fronts
import FrontierHistories.Forest

namespace FrontierHistoriesChallenge

open FrontierHistories FrontierHistories.GeneTree

variable {α : Type*} [PartialOrder α] [DecidableEq α]
variable {events completed : Finset α}

theorem history_length {order : List α} (h : IsHistory events order) :
    order.length = events.card := by
  exact FrontierHistories.history_length h

theorem completed_of_visit (h : Through events completed) :
    IsCompleted events completed := by
  exact FrontierHistories.completed_of_visit h

theorem count_through (ideal : IsCompleted events completed) :
    Nat.card (Through events completed) =
      Nat.card (History completed) * Nat.card (History (events \ completed)) := by
  exact FrontierHistories.count_through ideal

theorem through_hook_formula (ideal : IsCompleted events completed)
    (prefixCount : HasHookCount completed)
    (suffixCount : HasHookCount (events \ completed)) :
    Nat.card (Through events completed) =
      (completed.card.factorial / hooks completed) *
      ((events \ completed).card.factorial / hooks (events \ completed)) := by
  exact FrontierHistories.through_hook_formula ideal prefixCount suffixCount

theorem forest_hook_count (f : Forest) : f.count * f.hookProduct = f.size.factorial := by
  exact FrontierHistories.Forest.hook_count f

theorem through_forest_formula (ideal : IsCompleted events completed) (preForest postForest : Forest)
    (pre : History completed ≃ preForest.Schedule)
    (post : History (events \ completed) ≃ postForest.Schedule) :
    Nat.card (Through events completed) =
      (preForest.size.factorial / preForest.hookProduct) *
      (postForest.size.factorial / postForest.hookProduct) := by
  exact FrontierHistories.through_forest_formula ideal preForest postForest pre post

theorem full_front_count (t : GeneTree) : Nat.card t.totalChoices = t.frontCount := by
  exact FrontierHistories.full_front_count t

theorem pure_clade_factorization (side : Finset ℕ) (t : GeneTree) :
    Nat.card (t.sideChoices side) = ((t.maximalPure side).map frontCount).prod := by
  exact FrontierHistories.pure_clade_factorization side t

theorem configuration_count (left right : Finset ℕ) (t : GeneTree) :
    Nat.card (t.sideChoices left × t.sideChoices right) =
      ((t.maximalPure left).map frontCount).prod * ((t.maximalPure right).map frontCount).prod := by
  exact FrontierHistories.configuration_count left right t

theorem caterpillar_front_count (n : ℕ) : (caterpillar n).frontCount = n + 1 := by
  exact FrontierHistories.caterpillar_front_count n

end FrontierHistoriesChallenge
