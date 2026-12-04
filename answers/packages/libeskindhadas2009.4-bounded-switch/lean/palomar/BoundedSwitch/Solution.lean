import BoundedSwitch.Defs

set_option autoImplicit false

open scoped BigOperators

namespace BoundedSwitchChallenge

open BoundedSwitch

theorem fill_interval {X : Type} [Fintype X] (before : X → X → Prop)
    (trans : ∀ x y z, before x y → before y z → before x z)
    (acyclic : ∀ x, ¬ before x x)
    (lo hi : ℝ) (interval : lo < hi) (pins : X → Option ℝ)
    (inside : ∀ x a, pins x = some a → lo < a ∧ a < hi)
    (ordered : ∀ x y a b, before x y → pins x = some a → pins y = some b → a < b) :
    ∃ times : X → ℝ, (∀ x, lo < times x ∧ times x < hi) ∧
      (∀ x a, pins x = some a → times x = a) ∧
      ∀ x y, before x y → times x < times y := by
  sorry

theorem reduce_timing {H P : Type} (hostArc : H → H → Prop) (parasiteArc : P → P → Prop)
    (sig : Signature H P) (image : P → Placement H)
    (placementsValid : LocalChronology hostArc parasiteArc sig image)
    (host : H → ℝ) (parasite : P → ℝ)
    (full : FullTiming hostArc parasiteArc sig image host parasite) :
    ReducedTiming hostArc parasiteArc sig host parasite := by
  sorry

theorem complete_signature {H P : Type} [Fintype H] [Fintype P]
    (hostArc : H → H → Prop) (parasiteArc : P → P → Prop)
    (acyclic : ∀ p, ¬ Relation.TransGen parasiteArc p p)
    (sig : Signature H P) (image : P → Placement H)
    (placementsValid : LocalChronology hostArc parasiteArc sig image)
    (host : H → ℝ) (switch : P → ℝ)
    (possible : ReducedTiming hostArc parasiteArc sig host switch) :
    ∃ parasite : P → ℝ, FullTiming hostArc parasiteArc sig image host parasite ∧
      ∀ p, Switching parasiteArc sig p → parasite p = switch p := by
  sorry

theorem capped_timing_reduction {H P : Type} [Fintype H] [Fintype P]
    (hostArc : H → H → Prop) (parasiteArc : P → P → Prop)
    (acyclic : ∀ p, ¬ Relation.TransGen parasiteArc p p)
    (sig : Signature H P) (image : P → Placement H)
    (placementsValid : LocalChronology hostArc parasiteArc sig image) :
    (∃ host parasite, FullTiming hostArc parasiteArc sig image host parasite) ↔
      (∃ host switch, ReducedTiming hostArc parasiteArc sig host switch) := by
  sorry

theorem off_budget_charge (k d switched parents : Nat) (dup paidSwitch score : ℝ)
    (degree : 2 ≤ d) (more : k < switched) (nonnegative : 0 ≤ dup ∧ 0 ≤ paidSwitch)
    (charges : Charges d dup paidSwitch switched parents score) :
    LowerBound k d dup paidSwitch ≤ score := by
  sorry

theorem unrestricted_bounds {Solution : Type} (switches : Solution → Nat) (cost : Solution → ℝ)
    (k : Nat) (cappedBest offBudget : ℝ)
    (best : ∃ r, switches r ≤ k ∧ cost r = cappedBest)
    (low : ∀ r, switches r ≤ k → cappedBest ≤ cost r)
    (outside : ∀ r, k < switches r → offBudget ≤ cost r) :
    (∀ r, min cappedBest offBudget ≤ cost r) ∧
      (offBudget ≥ cappedBest → ∃ r, cost r = cappedBest ∧ ∀ q, cost r ≤ cost q) := by
  sorry

end BoundedSwitchChallenge
