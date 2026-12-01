import TrivialAlignment.Defs

namespace TrivialAlignment

/-- Consume exactly the current head when it agrees with the next supersequence letter. -/
def consumeLetter {α : Type*} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: w => if b = a then w else b :: w

def afterLetter {n : ℕ} {α : Type*} [DecidableEq α]
    (input : Fin (n + 1) → List α) (a : α) : Fin (n + 1) → List α :=
  fun i => consumeLetter a (input i)

def greedyColumn {n : ℕ} {α : Type*} [DecidableEq α]
    (input : Fin (n + 1) → List α) (a : α) : Column n α :=
  fun i => match input i with
    | [] => none
    | b :: _ => if b = a then some a else none

/-- Each supersequence letter supplies one actual alignment column.
Unused letters are all-gap columns and are allowed by the model. -/
def greedyAlignment {n : ℕ} {α : Type*} [DecidableEq α]
    (input : Fin (n + 1) → List α) : List α → Alignment n α
  | [] => []
  | a :: w => greedyColumn input a :: greedyAlignment (afterLetter input a) w

/-- Enforce the usual no-empty-column convention without changing any row. -/
def removeGapColumns {n : ℕ} {α : Type*} [DecidableEq α] :
    Alignment n α → Alignment n α
  | [] => []
  | c :: A => if (∃ i, c i ≠ none) then c :: removeGapColumns A else removeGapColumns A

end TrivialAlignment
