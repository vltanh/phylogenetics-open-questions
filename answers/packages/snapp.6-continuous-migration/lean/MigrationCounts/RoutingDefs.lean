module

public import MigrationCounts.TruncationDefs

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D : Type*} [Fintype D]

structure Parents (D : Type*) [Fintype D] where
  p : D → D → ℝ
  nn : ∀ i j, 0 ≤ p i j
  rows : ∀ i, ∑ j, p i j = 1

def items (x : Counts D) : List (Tag D) :=
  univ.toList.flatMap fun i => List.replicate (x i) i

def Tube (n : ℕ) (l f u : Payoff D) (ε : ℝ) :=
  ∀ x, size x ≤ n → Encloses (l x) (f x) (u x) ∧ Width (l x) (u x) ε

variable [DecidableEq D]

def tally (xs : List (Tag D)) : Counts D := fun i => xs.count i

def assign (P : Parents D) (f : Payoff D) : List (Tag D) → Counts D → ℝ
  | [], b => f b
  | i :: xs, b => ∑ d, P.p i.1 d * assign P f xs (gain b (d,i.2))

def route (P : Parents D) (f : Payoff D) (x : Counts D) := assign P f (items x) 0

def joinParents (p : D → D) : Parents D where
  p i j := if j = p i then 1 else 0
  nn i j := by split <;> norm_num
  rows i := by simp

def send (p : D → D) (x : Counts D) : Counts D :=
  tally ((items x).map fun i => (p i.1,i.2))

end MigrationCounts
