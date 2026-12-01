module
public import WeightedCleaning.Results
public section
namespace WeightedCleaningChallenge
open WeightedCleaning

/-- Theorem 1. -/
theorem four_cells : ∀ x y : Fin 4 → Bool,
    (∃ a b, demand x = some a ∧ demand y = some b ∧ a ≠ b) ↔
      Function.Injective (fun i => (x i,y i)) := by
  exact WeightedCleaning.four_cells

/-- Theorem 1. -/
theorem reach_bound (ws : List ℕ) (a : ℕ) (h : Reach ws a) : a ≤ ws.sum := by
  exact WeightedCleaning.reach_bound ws a h

/-- Theorem 1. -/
theorem realize_load (ws : List ℕ) (a : ℕ) (h : Reach ws a) : Costs ws a (ws.sum-a) := by
  exact WeightedCleaning.realize_load ws a h

/-- Theorem 1. -/
theorem pareto_lower (ws : List ℕ) (a b : ℕ) (h : Costs ws a b) :
    ∃ z, Reach ws z ∧ z ≤ a ∧ ws.sum-z ≤ b := by
  exact WeightedCleaning.pareto_lower ws a b h

/-- Theorem 1. -/
theorem interval_test (ws : List ℕ) (s t : ℕ) :
    Confused ws s t ↔ ∃ z, Reach ws z ∧ ws.sum-t ≤ z ∧ z ≤ s := by
  exact WeightedCleaning.interval_test ws s t

/-- Theorem 4. -/
theorem half_test (ws : List ℕ) (t : ℕ) (even : ws.sum=2*t) :
    Confused ws t t ↔ Reach ws t := by
  exact WeightedCleaning.half_test ws t even

/-- Theorem 2. -/
theorem compatible_family {Split Data : Type*} (bad : Split → Split → Prop)
    (pass : Data → Split → Prop) :
    (∀ q a b, pass q a → pass q b → ¬bad a b) ↔
      ∀ a b, bad a b → ¬∃ q, pass q a ∧ pass q b := by
  exact WeightedCleaning.compatible_family bad pass

end WeightedCleaningChallenge
