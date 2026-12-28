import Mathlib

namespace FrontierHistories

open scoped BigOperators

variable {α : Type*} [PartialOrder α]

/-- Descendant events must precede their ancestors. -/
def IsHistory (events : Finset α) (order : List α) : Prop :=
  order.Nodup ∧ (∀ x, x ∈ order ↔ x ∈ events) ∧
    order.Pairwise (fun earlier later => ¬ later < earlier)

def History (events : Finset α) := {order : List α // IsHistory events order}

/-- In the induced order on the eligible events, every prerequisite of a
completed event must already be completed. -/
def IsCompleted (events completed : Finset α) : Prop :=
  completed ⊆ events ∧
    ∀ ⦃a b⦄, a ∈ events → b ∈ completed → a < b → a ∈ completed

def Visits (completed : Finset α) (order : List α) : Prop :=
  ∀ x, x ∈ order.take completed.card ↔ x ∈ completed

def Through (events completed : Finset α) :=
  {h : History events // Visits completed h.val}

/-- Descendant subtree sizes in the given induced event forest. -/
noncomputable def hooks (events : Finset α) : ℕ := by
  classical
  exact ∏ v ∈ events, (events.filter (· ≤ v)).card

def HasHookCount (events : Finset α) : Prop :=
  Nat.card (History events) * hooks events = events.card.factorial

end FrontierHistories
