module

public import TemporalTraversal.Defs

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal

/-- A sequence using at most the specified number of edges. -/
inductive Route {α : Type} (R : α → α → Prop) : ℕ → α → α → Prop
  | stay (n : ℕ) (a : α) : Route R n a a
  | advance {a b c n} : R a b → Route R n b c → Route R (n+1) a c

abbrev Path {X : Type} [DecidableEq X] (A : Family X) (k : ℕ) :=
  Route (TierMove A k)

def credit : Event → ℕ
  | .tree => 0
  | .reticulation => 1

def spine {X : Type} [DecidableEq X] : ℕ → List (Cluster X) → List (Family X)
  | _, [] => []
  | _, [x] => [{x}]
  | 0, a :: b :: w => (a :: b :: w).toFinset :: spine 0 ((a ∪ b) :: w)
  | k+1, a :: b :: c :: w =>
      (a :: b :: c :: w).toFinset :: spine k ((a ∪ c) :: (b ∪ c) :: w)
  | _+1, [a,b] => [([a,b] : List (Cluster X)).toFinset]
termination_by _ w => w.length

def swapCost (k i : ℕ) := if i = 1 then 2*k+1 else 5

variable {X : Type} [DecidableEq X]

def Free (A : Family X) (s r : List (Family X)) :=
  (∃ k, InTier A k s) ∧ (∃ j, InTier A j r) ∧ OneRank s r

def Rising (A : Family X) (s r : List (Family X)) :=
  ∃ k j, InTier A k s ∧ InTier A j r ∧ k ≤ j ∧ j ≤ k+1 ∧ OneRank s r
end TemporalTraversal
