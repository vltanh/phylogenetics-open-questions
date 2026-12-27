module

public import Mathlib

/-! A unit-cost edit alignment pairs letters or puts one letter against a gap.
The cost counts every unequal pair and every gap. By choosing an entry of each column,
we describe the common words of tight balls and approximate every common word when
the triangle inequality has slack. The last two declarations give explicit families of
distinct midpoints, including a pair of equal-length words over three symbols. -/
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

namespace EditMidpointsChallenge

open EditMidpoints

variable {α : Type*} [DecidableEq α]

/-- The bounded alignment feasibility test uses the minimum unit edit distance. -/
theorem editDistance_le_iff (x y : List α) (d : ℕ) :
    editDistance x y ≤ d ↔ ∃ A : List (Column α), Aligns A x y ∧ cost A ≤ d := by
  sorry

/-- Theorem 1. The common words of a tight pair are precisely its specified blends. -/
theorem tight_blend (x y z : List α) (r s : ℕ) (htight : editDistance x y = r + s) :
    editDistance x z ≤ r ∧ editDistance z y ≤ s ↔
      ∃ (A : List (Column α)) (choices : List Bool),
        Aligns A x y ∧ cost A = r + s ∧ choices.length = A.length ∧
          secondCost A choices = r ∧ blend A choices = z := by
  sorry

/-- Theorem 2. Distance to a blend is bounded by the unused cost of its alignment. -/
theorem slack_blend (x y z : List α) (r s : ℕ)
    (hx : editDistance x z ≤ r) (hy : editDistance z y ≤ s) :
    ∃ (A : List (Column α)) (choices : List Bool),
      Aligns A x y ∧ cost A ≤ r + s ∧ choices.length = A.length ∧
        editDistance (blend A choices) z ≤ r + s - cost A ∧
          r + s - cost A ≤ r + s - editDistance x y := by
  sorry

/-- Corollary 3. Filtering the blends of a tight pair keeps exactly all feasible centers. -/
theorem tight_search_complete (words : List (List α)) (x y z : List α) (d : ℕ)
    (hx : x ∈ words) (hy : y ∈ words) (htight : editDistance x y = d + d) :
    IsCenter words d z ↔
      TightCandidate x y d z ∧ ∀ u ∈ words, u ≠ x → u ≠ y → editDistance z u ≤ d := by
  sorry

/-- Theorem 4. The binary pair admits one distinct midpoint per size-d index set. -/
theorem binary_midpoints (n d : ℕ) (hd : d ≤ n) :
    editDistance (alternating false true n) (alternating false true (n - d)) = 2 * d ∧
      Function.Injective (fun S : Finset (Fin n) => markedWord false true n S) ∧
      ∀ S : Finset (Fin n), S.card = d →
        editDistance (alternating false true n) (markedWord false true n S) = d ∧
          editDistance (markedWord false true n S) (alternating false true (n - d)) = d := by
  sorry

/-- Theorem 5. A separator gives equal-length endpoints, with independent choices on two sides. -/
theorem equal_length_midpoints (n e m : ℕ) (he : e ≤ n) (hm : 4 * e + 1 ≤ m) :
    (equalLengthLeft n e m).length = (equalLengthRight n e m).length ∧
      editDistance (equalLengthLeft n e m) (equalLengthRight n e m) = 4 * e ∧
      Function.Injective
        (fun ST : Finset (Fin n) × Finset (Fin n) => equalLengthMarked n m ST.1 ST.2) ∧
      ∀ S T : Finset (Fin n), S.card = e → T.card = e →
        editDistance (equalLengthLeft n e m) (equalLengthMarked n m S T) = 2 * e ∧
          editDistance (equalLengthMarked n m S T) (equalLengthRight n e m) = 2 * e := by
  sorry

end EditMidpointsChallenge
