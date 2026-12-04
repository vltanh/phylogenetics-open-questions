import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace BoundedSwitchChallenge

structure Placement (H : Type) where
  edge : H × H
  atEndpoint : Bool

structure Landing (H : Type) where
  donor : H × H
  receiver : H × H
  atEndpoint : Bool

abbrev Signature (H P : Type) := P → P → Option (Landing H)

def Vertical {H : Type} (hostArc : H → H → Prop) (start finish : Placement H) : Prop :=
  (start.atEndpoint = false ∧ start.edge = finish.edge) ∨
    Relation.ReflTransGen hostArc start.edge.2 finish.edge.1

def Switching {H P : Type} (parasiteArc : P → P → Prop) (sig : Signature H P)
    (p : P) : Prop :=
  ∃ q s, parasiteArc p q ∧ sig p q = some s

def LocalChronology {H P : Type} (hostArc : H → H → Prop) (parasiteArc : P → P → Prop)
    (sig : Signature H P) (image : P → Placement H) : Prop :=
  (∀ p, hostArc (image p).edge.1 (image p).edge.2) ∧
  ∀ p q, parasiteArc p q →
    match sig p q with
    | none => Vertical hostArc (image p) (image q)
    | some s =>
        hostArc s.receiver.1 s.receiver.2 ∧
        (image p).edge = s.donor ∧ (image p).atEndpoint = false ∧
        ¬ Vertical hostArc (image p) (image q) ∧
        Vertical hostArc ⟨s.receiver, s.atEndpoint⟩ (image q)

def TimingWindow {H : Type} (date : H → ℝ) (edge : H × H) (isEndpoint : Bool)
    (value : ℝ) : Prop :=
  date edge.1 < value ∧ (if isEndpoint then value = date edge.2 else value < date edge.2)

def ReducedTiming {H P : Type} (hostArc : H → H → Prop) (parasiteArc : P → P → Prop)
    (sig : Signature H P) (host : H → ℝ) (switch : P → ℝ) : Prop :=
  (∀ x y, hostArc x y → host x < host y) ∧
  (∀ p q s, parasiteArc p q → sig p q = some s →
    TimingWindow host s.donor false (switch p) ∧
    TimingWindow host s.receiver s.atEndpoint (switch p)) ∧
  ∀ p q, Switching parasiteArc sig p → Switching parasiteArc sig q →
    Relation.TransGen parasiteArc p q → switch p < switch q

def FullTiming {H P : Type} (hostArc : H → H → Prop) (parasiteArc : P → P → Prop)
    (sig : Signature H P) (image : P → Placement H) (host : H → ℝ) (parasite : P → ℝ) :
    Prop :=
  (∀ x y, hostArc x y → host x < host y) ∧
  (∀ p q, parasiteArc p q → parasite p < parasite q) ∧
  (∀ p, TimingWindow host (image p).edge (image p).atEndpoint (parasite p)) ∧
  ∀ p q s, parasiteArc p q → sig p q = some s →
    TimingWindow host s.receiver s.atEndpoint (parasite p)

def LowerBound (k d : Nat) (dup paidSwitch : ℝ) : ℝ :=
  ((k + 1 : Nat) : ℝ) * (dup + paidSwitch) +
    (((k + d - 1) / (d - 1) : Nat) : ℝ) * dup

def Charges (d : Nat) (dup paidSwitch : ℝ) (switched parents : Nat) (score : ℝ) : Prop :=
  switched ≤ (d - 1) * parents ∧
  (switched : ℝ) * (dup + paidSwitch) + (parents : ℝ) * dup ≤ score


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
