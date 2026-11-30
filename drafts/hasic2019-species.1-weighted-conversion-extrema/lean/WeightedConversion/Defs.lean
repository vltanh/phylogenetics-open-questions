import Mathlib

/-!
Concrete binary species trees, extended duplication/loss histories, pruning,
and the same-species conversion pairing of Hasić--Tannier (2019).

A multiset of conversion locations is exactly the cardinality quotient of an
injective same-location duplication--loss matching: occurrences, not just
locations, are counted.  It does not impose an extra chronology restriction.
-/

namespace WeightedConversion

inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α
  deriving DecidableEq, Repr

namespace Tree
variable {α : Type*} [DecidableEq α]

def labels : Tree α → Finset α
  | .leaf a => {a}
  | .fork A B => labels A ∪ labels B

def size : Tree α → ℕ
  | .leaf _ => 1
  | .fork A B => size A + size B

def unique : Tree α → Prop
  | .leaf _ => True
  | .fork A B => unique A ∧ unique B ∧ Disjoint (labels A) (labels B)

def copies (a : α) : Tree α → ℕ
  | .leaf b => if a = b then 1 else 0
  | .fork A B => copies a A + copies a B

def doubled : Tree α → Tree α
  | .leaf a => .fork (.leaf a) (.leaf a)
  | .fork A B => .fork (doubled A) (doubled B)

def cherry : Tree α → Tree α → ℕ
  | .leaf a, .leaf b => if a = b then 1 else 0
  | _, _ => 0

def cherries : Tree α → ℕ
  | .leaf _ => 0
  | .fork A B => cherries A + cherries B + cherry A B

def leafLocations : Tree α → Multiset (Tree α)
  | .leaf a => {.leaf a}
  | .fork A B => leafLocations A + leafLocations B

end Tree

open Tree
variable {α : Type*} [DecidableEq α]

def merge : Option (Tree α) → Option (Tree α) → Option (Tree α)
  | none, B => B
  | A, none => A
  | some A, some B => some (.fork A B)

def optionLabels : Option (Tree α) → Finset α
  | none => ∅
  | some A => A.labels

def optionCopies (a : α) : Option (Tree α) → ℕ
  | none => 0
  | some A => A.copies a

def optionCherries : Option (Tree α) → ℕ
  | none => 0
  | some A => A.cherries

/-- An extended DL history starting with one lineage at the root of `S`.
`loss` is a lost leaf; `tip` an observed gene; `dup` has both children in
one species; `split` sends one child into each daughter species. -/
inductive History : Tree α → Type where
  | loss (S : Tree α) : History S
  | tip (a : α) : History (.leaf a)
  | dup {S : Tree α} : History S → History S → History S
  | split {A B : Tree α} : History A → History B → History (.fork A B)

namespace History

def project {S : Tree α} : History S → Option (Tree α)
  | .loss _ => none
  | .tip a => some (.leaf a)
  | .dup R Q => merge (project R) (project Q)
  | .split R Q => merge (project R) (project Q)

def dups {S : Tree α} : History S → Multiset (Tree α)
  | .loss _ => 0
  | .tip _ => 0
  | .dup R Q => {S} + dups R + dups Q
  | .split R Q => dups R + dups Q

def losses {S : Tree α} : History S → Multiset (Tree α)
  | .loss _ => {S}
  | .tip _ => 0
  | .dup R Q => losses R + losses Q
  | .split R Q => losses R + losses Q

def D {S : Tree α} (R : History S) : ℕ := R.dups.card

def L {S : Tree α} (R : History S) : ℕ := R.losses.card

def baseline : (S : Tree α) → History S
  | .leaf a => .dup (.tip a) (.tip a)
  | .fork A B => .split (baseline A) (baseline B)

def lostCopy : (S : Tree α) → History S
  | .leaf a => .loss (.leaf a)
  | .fork A B => .split (lostCopy A) (lostCopy B)

def reserve (S : Tree α) : History S := .dup (baseline S) (lostCopy S)

end History

/-- Counts of conversions at each species location.  The two multiset
inequalities say that distinct duplication and loss occurrences are used. -/
structure Pairing {S : Tree α} (R : History S) where
  converted : Multiset (Tree α)
  le_dups : converted ≤ R.dups
  le_losses : converted ≤ R.losses

namespace Pairing

def none {S : Tree α} (R : History S) : Pairing R :=
  ⟨0, zero_le _, zero_le _⟩

def C {S : Tree α} {R : History S} (P : Pairing R) : ℕ := P.converted.card

def cost {S : Tree α} {R : History S} (P : Pairing R) (d l c : ℝ) : ℝ :=
  d * (R.D - P.C : ℕ) + l * (R.L - P.C : ℕ) + c * P.C

end Pairing

/-- Number of events on the ancestral species path of a taxon. -/
def along (a : α) (M : Multiset (Tree α)) : ℕ :=
  (M.filter (fun S => a ∈ S.labels)).card

/-- Every completed history is allowed; the original observed tree is imposed
by erasure.  Hidden duplications are unrestricted. -/
def attainable (S : Tree α) (d l c : ℝ) : Set ℝ :=
  {v | ∃ R : History S, R.project = some S.doubled ∧
    ∃ P : Pairing R, v = P.cost d l c}

/-- A species caterpillar with labels `0, ..., k`. -/
def comb : ℕ → Tree ℕ
  | 0 => .leaf 0
  | k + 1 => .fork (comb k) (.leaf (k + 1))

end WeightedConversion
