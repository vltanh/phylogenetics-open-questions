import FrontierHistories.FrontsDefs
import FrontierHistories.ForestDefs

namespace FrontierHistoriesChallenge

open FrontierHistories FrontierHistories.GeneTree

variable {α : Type*} [PartialOrder α] [DecidableEq α]
variable {events completed : Finset α}

theorem history_length {order : List α} (h : IsHistory events order) :
    order.length = events.card := by
  sorry

theorem completed_of_visit (h : Through events completed) :
    IsCompleted events completed := by
  sorry

theorem count_through (ideal : IsCompleted events completed) :
    Nat.card (Through events completed) =
      Nat.card (History completed) * Nat.card (History (events \ completed)) := by
  sorry

theorem through_hook_formula (ideal : IsCompleted events completed)
    (prefixCount : HasHookCount completed)
    (suffixCount : HasHookCount (events \ completed)) :
    Nat.card (Through events completed) =
      (completed.card.factorial / hooks completed) *
      ((events \ completed).card.factorial / hooks (events \ completed)) := by
  sorry

theorem forest_hook_count (f : Forest) : f.count * f.hookProduct = f.size.factorial := by
  sorry

theorem through_forest_formula (ideal : IsCompleted events completed) (preForest postForest : Forest)
    (pre : History completed ≃ preForest.Schedule)
    (post : History (events \ completed) ≃ postForest.Schedule) :
    Nat.card (Through events completed) =
      (preForest.size.factorial / preForest.hookProduct) *
      (postForest.size.factorial / postForest.hookProduct) := by
  sorry

theorem full_front_count (t : GeneTree) : Nat.card t.totalChoices = t.frontCount := by
  sorry

theorem pure_clade_factorization (side : Finset ℕ) (t : GeneTree) :
    Nat.card (t.sideChoices side) = ((t.maximalPure side).map frontCount).prod := by
  sorry

theorem configuration_count (left right : Finset ℕ) (t : GeneTree) :
    Nat.card (t.sideChoices left × t.sideChoices right) =
      ((t.maximalPure left).map frontCount).prod * ((t.maximalPure right).map frontCount).prod := by
  sorry

theorem caterpillar_front_count (n : ℕ) : (caterpillar n).frontCount = n + 1 := by
  sorry

end FrontierHistoriesChallenge
