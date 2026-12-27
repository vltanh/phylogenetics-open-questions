module

public import Mathlib

/-! Unit-cost alignments and words obtained by choosing their column entries. -/
@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace EditMidpoints

variable {α : Type*}

/-- A column recording a letter pair, a letter against a gap, or a gap against a letter. -/
inductive Column (α : Type*) where
  | both (a b : α)
  | first (a : α)
  | second (b : α)

/-- The entry from the first row, with `none` denoting the gap. -/
def Column.left : Column α → Option α
  | .both a _ => some a
  | .first a => some a
  | .second _ => none

/-- The entry from the second row. -/
def Column.right : Column α → Option α
  | .both _ b => some b
  | .first _ => none
  | .second b => some b

def Column.cost [DecidableEq α] (column : Column α) : ℕ :=
  if column.left = column.right then 0 else 1

/-- The gap-erased projections are precisely the specified words. -/
def Aligns (A : List (Column α)) (x y : List α) : Prop :=
  A.filterMap Column.left = x ∧ A.filterMap Column.right = y

def cost [DecidableEq α] (A : List (Column α)) : ℕ :=
  (A.map Column.cost).sum

/-- The minimum alignment cost, equivalently the unit Levenshtein distance. -/
noncomputable def editDistance [DecidableEq α] (x y : List α) : ℕ :=
  sInf {c : ℕ | ∃ A : List (Column α), Aligns A x y ∧ cost A = c}

/-- With one Boolean per column, true chooses the second entry. -/
def blend (A : List (Column α)) (choices : List Bool) : List α :=
  (A.zip choices).filterMap fun (column, takeSecond) =>
    if takeSecond then column.right else column.left

/-- Counts the edit columns chosen from the second row. -/
def secondCost [DecidableEq α] (A : List (Column α)) (choices : List Bool) : ℕ :=
  ((A.zip choices).map fun (column, takeSecond) =>
    if takeSecond then column.cost else 0).sum

/-- The radius-`d` test for every word of the input list. -/
def IsCenter [DecidableEq α] (words : List (List α)) (d : ℕ) (z : List α) : Prop :=
  ∀ u ∈ words, editDistance z u ≤ d

/-- The candidates encoded by a tight pair's optimal alignments. -/
def TightCandidate [DecidableEq α] (x y : List α) (d : ℕ) (z : List α) : Prop :=
  ∃ (A : List (Column α)) (choices : List Bool),
    Aligns A x y ∧ cost A = d + d ∧ choices.length = A.length ∧
      secondCost A choices = d ∧ blend A choices = z

def alternating {β : Type*} (zero one : β) (n : ℕ) : List β :=
  (List.replicate n [zero, one]).flatten

/-- Retain all copies of `one` and remove the marked blocks' copies of `zero`. -/
def markedWord {β : Type*} (zero one : β) (n : ℕ) (S : Finset (Fin n)) : List β :=
  (List.finRange n).flatMap fun i => if i ∈ S then [one] else [zero, one]

def equalLengthLeft (n e m : ℕ) : List (Fin 3) :=
  alternating 0 1 n ++ List.replicate m 2 ++ alternating 0 1 (n - e)

def equalLengthRight (n e m : ℕ) : List (Fin 3) :=
  alternating 0 1 (n - e) ++ List.replicate m 2 ++ alternating 0 1 n

def equalLengthMarked (n m : ℕ) (S T : Finset (Fin n)) : List (Fin 3) :=
  markedWord 0 1 n S ++ List.replicate m 2 ++ markedWord 0 1 n T

end EditMidpoints
-- END SHARED DEFINITIONS
