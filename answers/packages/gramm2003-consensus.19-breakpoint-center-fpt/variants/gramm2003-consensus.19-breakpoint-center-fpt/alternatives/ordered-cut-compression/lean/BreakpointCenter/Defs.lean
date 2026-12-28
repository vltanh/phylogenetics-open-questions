import Mathlib

namespace BreakpointCenter

def distance {α : Type*} [DecidableEq α] (A C : Finset α) : ℕ := (A \ C).card

structure Constraint (α : Type*) where
  support : Finset α
  threshold : ℕ

def Good {α : Type*} [DecidableEq α] (cs : List (Constraint α)) (S : Finset α) : Prop :=
  ∀ c ∈ cs, c.threshold ≤ (S ∩ c.support).card

def Ext {α : Type*} [DecidableEq α] (valid : Finset α → Prop) (S : Finset α) : Prop :=
  ∃ W, S ⊆ W ∧ valid W

/-- A finite search with one unit of fuel for each new tagged edit. The valid predicate
contains the separate removal/insertion budgets and actual signed-path feasibility. -/
def Search {α : Type*} [DecidableEq α] (cs : List (Constraint α))
    (valid : Finset α → Prop) : ℕ → Finset α → Prop
  | 0, S => Good cs S ∧ Ext valid S
  | fuel + 1, S => (Good cs S ∧ Ext valid S) ∨
      ∃ c ∈ cs, (S ∩ c.support).card < c.threshold ∧
        ∃ x ∈ c.support, x ∉ S ∧ Search cs valid fuel (insert x S)

/-- Relative gap ranks and fixed marked ports determine the signature. A concrete placement
selects strictly increasing cut positions in each gap. -/
def Layout {g : Type*} (count len : g → ℕ) : Prop :=
  ∃ f : (i : g) → Fin (count i) → Fin (len i), ∀ i, StrictMono (f i)

def ShortLayout {g : Type*} (count len : g → ℕ) (t : ℕ) : Prop :=
  ∃ f : (i : g) → Fin (count i) → Fin (len i),
    (∀ i, StrictMono (f i)) ∧ ∀ i j, (f i j).val < t

/-- Q is an arbitrary signature type: it can encode a matching of ordered cut ports.
validSig depends on the signature and relative ranks, not concrete gap positions. -/
def Completion {g Q : Type*} (len : g → ℕ) (validSig : (g → ℕ) → Q → Prop)
    (t : ℕ) : Prop :=
  ∃ count q, (∀ i, count i ≤ t) ∧ validSig count q ∧ Layout count len

def ShortCompletion {g Q : Type*} (len : g → ℕ) (validSig : (g → ℕ) → Q → Prop)
    (t : ℕ) : Prop :=
  ∃ count q, (∀ i, count i ≤ t) ∧ validSig count q ∧ ShortLayout count len t

end BreakpointCenter
