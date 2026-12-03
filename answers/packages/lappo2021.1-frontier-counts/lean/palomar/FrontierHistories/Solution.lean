import FrontierHistories.Forest

namespace FrontierHistoriesChallenge

open FrontierHistories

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

end FrontierHistoriesChallenge
