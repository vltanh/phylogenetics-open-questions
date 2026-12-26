module

public import Mathlib

@[expose] public section

namespace GapShapes

/-- An output block contains a left-profile block, a right-profile block, or both. -/
inductive Step where
  | left | right | both
  deriving DecidableEq, Repr

abbrev Word := List Step

def prepend (s : Step) (T : Finset Word) : Finset Word :=
  T.image (List.cons s)

/-- Number of occupied last-letter columns. -/
def ones : List Bool → ℕ
  | [] => 0
  | false :: a => ones a
  | true :: a => ones a + 1

/-- All interleavings of two lists of nonempty anchor blocks. -/
def traces : ℕ → ℕ → Finset Word
  | 0, 0 => {[]}
  | r + 1, 0 => prepend .left (traces r 0)
  | 0, s + 1 => prepend .right (traces 0 s)
  | r + 1, s + 1 =>
      prepend .left (traces r (s + 1)) ∪
      prepend .right (traces (r + 1) s) ∪
      prepend .both (traces r s)
termination_by r s => r + s

/-- Suppress a merged column if it contains no last-letter anchor. -/
def emit : Bool → Bool → Word → Word
  | false, false, w => w
  | true, false, w => .left :: w
  | false, true, w => .right :: w
  | true, true, w => .both :: w

/-- Literal column-merge recurrence, recording only columns containing anchors.
`a[i]` is true exactly when some row has its last letter in column `i`.
Empty rows are represented by a fixed initial sentinel, outside the word. -/
def mergeWords : List Bool → List Bool → Finset Word
  | [], [] => {[]}
  | a :: as, [] => (mergeWords as []).image (emit a false)
  | [], b :: bs => (mergeWords [] bs).image (emit false b)
  | a :: as, b :: bs =>
      (mergeWords as (b :: bs)).image (emit a false) ∪
      (mergeWords (a :: as) bs).image (emit false b) ∪
      (mergeWords as bs).image (emit a b)
termination_by a b => a.length + b.length

/-- Delannoy numbers; this is a count, not an asymptotic approximation. -/
def delannoy : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | r + 1, s + 1 =>
      delannoy r (s + 1) + delannoy (r + 1) s + delannoy r s
termination_by r s => r + s

/-- Positive last-letter indices; zero means a row has not yet had a letter. -/
def anchors {k : ℕ} (last : Fin k → ℕ) : Finset ℕ :=
  (Finset.univ.image last).erase 0

/-- Rows with no letter in a suffix of length `L` ending at column `N`. -/
def missing {k : ℕ} (last : Fin k → ℕ) (N L : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun u => last u ≤ N - L)

/-- Raw state count in the lossless last-letter block representation. -/
def stateCount {k l : ℕ} (a : Fin k → ℕ) (b : Fin l → ℕ) : ℕ :=
  delannoy (anchors a).card (anchors b).card

/-- The number of left-profile anchor blocks consumed by a word. -/
def leftUses : Word → ℕ
  | [] => 0
  | .left :: w => leftUses w + 1
  | .right :: w => leftUses w
  | .both :: w => leftUses w + 1

/-- The number of right-profile anchor blocks consumed by a word. -/
def rightUses : Word → ℕ
  | [] => 0
  | .left :: w => rightUses w
  | .right :: w => rightUses w + 1
  | .both :: w => rightUses w + 1

/-- A concrete output block records its left and right rows separately.
The row types are disjoint even when they have the same underlying type. -/
abbrev RowBlock (α β : Type*) := Finset α × Finset β

/-- Attach the actual row blocks to a word. The unused cases are total-function
defaults; the decoding theorem assumes exactly the required number of blocks. -/
def decorate {α β : Type*} :
    Word → List (Finset α) → List (Finset β) → List (RowBlock α β)
  | [], _, _ => []
  | .left :: w, a :: as, bs => (a, ∅) :: decorate w as bs
  | .right :: w, as, b :: bs => (∅, b) :: decorate w as bs
  | .both :: w, a :: as, b :: bs => (a, b) :: decorate w as bs
  | _, _, _ => []

/-- Read the side or sides present in every nonempty output block. -/
def decode {α β : Type*} : List (RowBlock α β) → Word
  | [] => []
  | (a, b) :: rest => emit (decide a.Nonempty) (decide b.Nonempty) (decode rest)

/-- The rows whose latest letter is at a specified original column. -/
def lastBlock {k : ℕ} (last : Fin k → ℕ) (c : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun u => last u = c)

/-- The actual nonempty row blocks, in positive last-column order.
The possible shared zero block is kept separately. -/
def anchorBlocks {k : ℕ} (last : Fin k → ℕ) : List (Finset (Fin k)) :=
  ((anchors last).sort (· ≤ ·)).map (lastBlock last)

/-- The full original-column mask, with an entry for each column from 1 to N.
It marks exactly the columns containing at least one final row letter. -/
def anchorMask {k : ℕ} (last : Fin k → ℕ) (N : ℕ) : List Bool :=
  (List.Ico 1 (N + 1)).map (fun c => decide (c ∈ anchors last))

/-- Prepend the single fixed block of unseen rows, when it is nonempty. -/
def withSentinel {α β : Type*} (a : Finset α) (b : Finset β)
    (shape : List (RowBlock α β)) : List (RowBlock α β) :=
  if a.Nonempty ∨ b.Nonempty then (a, b) :: shape else shape

end GapShapes
