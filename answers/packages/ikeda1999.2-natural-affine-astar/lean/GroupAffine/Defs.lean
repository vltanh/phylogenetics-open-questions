import Mathlib

open scoped BigOperators

namespace GroupAffineChallenge

abbrev Move (k : ℕ) := Finset (Fin k)
abbrev Coordinate (k : ℕ) := Fin k → ℕ
abbrev Column (α : Type) (r : ℕ) := Fin r → Option α

structure Profiles (α : Type) (k r : ℕ) where
  owner : Fin r → Fin k
  columns : Fin k → List (Column α r)

structure Affine (α : Type) (r : ℕ) where
  substitution : α → α → ℤ
  opening : ℕ
  extension : ℕ
  weight : Fin r → Fin r → ℕ

inductive Mode where
  | flush | left | right
  deriving DecidableEq

def visibleMode {α : Type} : Option α × Option α → Option Mode
  | (none, none) => none
  | (some _, some _) => some .flush
  | (some _, none) => some .left
  | (none, some _) => some .right

def pairMode {α : Type} (start : Mode) (cells : List (Option α × Option α)) : Mode :=
  cells.foldl (fun previous cell => (visibleMode cell).getD previous) start

def compareTimes (left right : ℕ) : Mode :=
  if right < left then .left else if left < right then .right else .flush

def charge {α : Type} (substitution : α → α → ℤ) (openCost extendCost : ℕ)
    (previous : Mode) : Option α × Option α → ℤ
  | (none, none) => 0
  | (some a, some b) => substitution a b
  | (some _, none) => (extendCost : ℤ) + if previous = .left then 0 else (openCost : ℤ)
  | (none, some _) => (extendCost : ℤ) + if previous = .right then 0 else (openCost : ℤ)

def pairScore {α : Type} (substitution : α → α → ℤ) (openCost extendCost : ℕ) :
    Mode → List (Option α × Option α) → ℤ
  | _, [] => 0
  | previous, cell :: tail =>
    charge substitution openCost extendCost previous cell +
      pairScore substitution openCost extendCost ((visibleMode cell).getD previous) tail

def unsilenced {α : Type} (cells : List (Option α × Option α)) :=
  cells.filter (fun cell => (visibleMode cell).isSome)

def firstMode {α : Type} (cells : List (Option α × Option α)) : Mode :=
  ((unsilenced cells).head?.bind visibleMode).getD .flush

def continues (previous upcoming : Mode) : ℤ :=
  if upcoming = .flush then 0 else if previous = upcoming then 1 else 0

def advance {k : ℕ} (x : Coordinate k) (move : Move k) : Coordinate k :=
  fun g => x g + if g ∈ move then 1 else 0

def consume {k : ℕ} (x : Coordinate k) (moves : List (Move k)) : Coordinate k :=
  moves.foldl advance x

def validFrom {k : ℕ} (lengths : Coordinate k) : Coordinate k → List (Move k) → Prop
  | _, [] => True
  | x, head :: tail =>
    head.Nonempty ∧ (∀ g ∈ head, x g < lengths g) ∧ validFrom lengths (advance x head) tail

def lengths {α : Type} {k r : ℕ} (profiles : Profiles α k r) : Coordinate k :=
  fun g => (profiles.columns g).length

def noEmptyColumns {α : Type} {k r : ℕ} (profiles : Profiles α k r) : Prop :=
  ∀ g, ∀ col ∈ profiles.columns g, ∃ i, profiles.owner i = g ∧ (col i).isSome

def zeroCoordinate (k : ℕ) : Coordinate k := fun _ => 0

def letterAt {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (g : Fin k) (i : Fin r) (zeroBased : ℕ) : Option α :=
  ((profiles.columns g)[zeroBased]?).bind (fun col => col i)

def fixedColumn {α : Type} {k r : ℕ} (profiles : Profiles α k r) (x : Coordinate k)
    (move : Move k) : Column α r :=
  fun i => let g := profiles.owner i
           if g ∈ move then letterAt profiles g i (x g) else none

def realize {α : Type} {k r : ℕ} (profiles : Profiles α k r) :
    Coordinate k → List (Move k) → List (Column α r)
  | _, [] => []
  | x, move :: tail => fixedColumn profiles x move :: realize profiles (advance x move) tail

def placedMoves {k : ℕ} : Coordinate k → List (Move k) → List (Coordinate k × Move k)
  | _, [] => []
  | x, move :: tail => (advance x move, move) :: placedMoves (advance x move) tail

def lastLocal {α : Type} {k r : ℕ} (profiles : Profiles α k r) (x : Coordinate k)
    (g : Fin k) (i : Fin r) : ℕ :=
  (((List.range (x g)).reverse.find? (fun n => (letterAt profiles g i n).isSome)).map Nat.succ).getD 0

def liveKeys {α : Type} {k r : ℕ} (profiles : Profiles α k r) (x : Coordinate k)
    (g : Fin k) : Finset ℕ :=
  (((Finset.univ : Finset (Fin r)).filter (fun i => profiles.owner i = g)).image
    (lastLocal profiles x g)).erase 0

def liveHistory {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (x : Coordinate k) (moves : List (Move k)) : List (Move k) :=
  let batches := (placedMoves (zeroCoordinate k) moves).map
    (fun step => step.2.filter (fun g => step.1 g ∈ liveKeys profiles x g))
  batches.filter (fun batch => decide batch.Nonempty)

def occurrences {k : ℕ} (history : List (Move k)) (g : Fin k) : ℕ :=
  (history.filter (fun batch => decide (g ∈ batch))).length

def historyTime {α : Type} {k r : ℕ} (profiles : Profiles α k r) (x : Coordinate k)
    (history : List (Move k)) (i : Fin r) : ℕ :=
  let g := profiles.owner i
  let key := lastLocal profiles x g i
  let rank := ((liveKeys profiles x g).filter (fun n => n < key)).card
  let batches := (List.range history.length).filter (fun n => decide (g ∈ (history[n]?).getD ∅))
  if key = 0 then 0 else ((batches[rank]?).map Nat.succ).getD 0

def restrictMoves {k : ℕ} (g h : Fin k) (moves : List (Move k)) : List (Move k) :=
  (moves.map (fun batch => batch.filter (fun t => t = g ∨ t = h))).filter
    (fun batch => decide batch.Nonempty)

def cellsOf {α : Type} {r : ℕ} (i j : Fin r) (cols : List (Column α r)) :=
  cols.map (fun col => (col i, col j))

def rowTail {α : Type} {k r : ℕ} (profiles : Profiles α k r) (costs : Affine α r)
    (x : Coordinate k) (history : List (Move k)) (moves : List (Move k)) (i j : Fin r) : ℤ :=
  let start := compareTimes (historyTime profiles x history i) (historyTime profiles x history j)
  (costs.weight i j : ℤ) *
    pairScore costs.substitution costs.opening costs.extension start
      (cellsOf i j (realize profiles x moves))

def groupedTail {α : Type} {k r : ℕ} (profiles : Profiles α k r) (costs : Affine α r)
    (x : Coordinate k) (history : List (Move k)) (moves : List (Move k)) (g h : Fin k) : ℤ :=
  ∑ i : Fin r, ∑ j : Fin r,
    if profiles.owner i = g ∧ profiles.owner j = h then
      rowTail profiles costs x history moves i j else 0

def totalTail {α : Type} {k r : ℕ} (profiles : Profiles α k r) (costs : Affine α r)
    (x : Coordinate k) (history : List (Move k)) (moves : List (Move k)) : ℤ :=
  ∑ g : Fin k, ∑ h : Fin k,
    if g < h then groupedTail profiles costs x history moves g h else 0

def pairComplete {k : ℕ} (length : Coordinate k) (x : Coordinate k) (g h : Fin k)
    (moves : List (Move k)) : Prop :=
  validFrom length x moves ∧ moves = restrictMoves g h moves ∧
    consume x moves g = length g ∧ consume x moves h = length h

def nextLocal {α : Type} {k r : ℕ} (profiles : Profiles α k r) (x : Coordinate k)
    (g : Fin k) (i : Fin r) : ℕ :=
  (((List.range (lengths profiles g - x g)).find? (fun n =>
    (letterAt profiles g i (x g + n)).isSome)).map (fun n => x g + n + 1)).getD
    (lengths profiles g + 1)

def deadlineMode {k : ℕ} (g h : Fin k) (firstLeft firstRight : ℕ)
    (steps : List (Coordinate k × Move k)) : Mode :=
  let found := steps.find? (fun step => decide (firstLeft ≤ step.1 g ∨ firstRight ≤ step.1 h))
  match found with
  | none => .flush
  | some step =>
    if firstRight ≤ step.1 h then
      if firstLeft ≤ step.1 g then .flush else .right
    else .left

def profileDifference {α : Type} {k r : ℕ} (profiles : Profiles α k r) (costs : Affine α r)
    (x : Coordinate k) (s t moves : List (Move k)) (g h : Fin k) : ℤ :=
  groupedTail profiles costs x s moves g h - groupedTail profiles costs x t moves g h

def IsProfileMargin {α : Type} {k r : ℕ} (profiles : Profiles α k r) (costs : Affine α r)
    (x : Coordinate k) (s t : List (Move k)) (g h : Fin k) (bound : ℤ) : Prop :=
  IsGreatest
    { val | ∃ moves, pairComplete (lengths profiles) x g h moves ∧
        val = profileDifference profiles costs x s t moves g h } bound

def IsProfileMinimum {α : Type} {k r : ℕ} (profiles : Profiles α k r) (costs : Affine α r)
    (x : Coordinate k) (s : List (Move k)) (g h : Fin k) (bound : ℤ) : Prop :=
  IsLeast
    { val | ∃ moves, pairComplete (lengths profiles) x g h moves ∧
        val = groupedTail profiles costs x s moves g h } bound

def remainingLetters {α : Type} {k r : ℕ} (profiles : Profiles α k r) (x : Coordinate k)
    (i : Fin r) : List α :=
  let g := profiles.owner i
  ((profiles.columns g).drop (x g)).filterMap (fun col => col i)

def IsRowMinimum {α : Type} {k r : ℕ} (profiles : Profiles α k r) (costs : Affine α r)
    (x : Coordinate k) (history : List (Move k)) (i j : Fin r) (bound : ℤ) : Prop :=
  let incoming := compareTimes (historyTime profiles x history i) (historyTime profiles x history j)
  IsLeast { val | ∃ cells : List (Option α × Option α),
    unsilenced cells = cells ∧
    cells.filterMap Prod.fst = remainingLetters profiles x i ∧
    cells.filterMap Prod.snd = remainingLetters profiles x j ∧
    val = (costs.weight i j : ℤ) *
      pairScore costs.substitution costs.opening costs.extension incoming cells } bound

def sumRowsInPair {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (values : Fin r → Fin r → ℤ) (g h : Fin k) : ℤ :=
  ∑ i : Fin r, ∑ j : Fin r,
    if profiles.owner i = g ∧ profiles.owner j = h then values i j else 0

def overGroups {k : ℕ} (values : Fin k → Fin k → ℤ) : ℤ :=
  ∑ g : Fin k, ∑ h : Fin k, if g < h then values g h else 0

def gridDifference {α : Type} {k r : ℕ} (profiles : Profiles α k r) (costs : Affine α r)
    (x : Coordinate k) (s t moves : List (Move k)) (g h : Fin k) : ℤ :=
  ∑ i : Fin r, ∑ j : Fin r,
    if profiles.owner i = g ∧ profiles.owner j = h then
      let first := deadlineMode g h (nextLocal profiles x g i) (nextLocal profiles x h j)
        (placedMoves x moves)
      let beforeS := compareTimes (historyTime profiles x s i) (historyTime profiles x s j)
      let beforeT := compareTimes (historyTime profiles x t i) (historyTime profiles x t j)
      (costs.weight i j : ℤ) * (costs.opening : ℤ) *
        (continues beforeT first - continues beforeS first)
    else 0

end GroupAffineChallenge
