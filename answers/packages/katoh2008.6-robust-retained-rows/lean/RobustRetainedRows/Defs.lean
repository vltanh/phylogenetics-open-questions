import Mathlib

open scoped BigOperators

namespace RobustRetainedRows

inductive Move
  | paired | insert | delete
  deriving DecidableEq

structure Vertex where
  query : ℕ
  column : ℕ
  last : Move
  deriving DecidableEq

abbrev Path := List Move
abbrev Decision := Option Path

def start : Vertex := ⟨0, 0, .paired⟩

def step (v : Vertex) : Move → Vertex
  | .paired => ⟨v.query + 1, v.column + 1, .paired⟩
  | .insert => ⟨v.query + 1, v.column, .insert⟩
  | .delete => ⟨v.query, v.column + 1, .delete⟩

def walk (v : Vertex) : Path → List (Vertex × Move)
  | [] => []
  | e :: rest => (v, e) :: walk (step v e) rest

def endpoint (v : Vertex) (path : Path) : Vertex :=
  path.foldl step v

def within (n m : ℕ) (v : Vertex) : Prop :=
  v.query ≤ n ∧ v.column ≤ m

def segment (n m : ℕ) (a b : Vertex) (path : Path) : Prop :=
  within n m a ∧ within n m b ∧ endpoint a path = b ∧
    ∀ ve ∈ walk a path, within n m (step ve.1 ve.2)

def complete (n m : ℕ) (path : Path) : Prop :=
  ∃ last, segment n m start ⟨n, m, last⟩ path

def takesQuery : Move → Bool
  | .delete => false
  | _ => true

def matchColumn (v : Vertex) : Move → Option ℕ
  | .paired => some v.column
  | _ => none

def matched (path : Path) (i j : ℕ) : Prop :=
  ∃ v, (v, .paired) ∈ walk start path ∧ v.query = i ∧ v.column = j

def targetOf (path : Path) (i : ℕ) : Option ℕ :=
  (((walk start path).find? (fun ve => ve.1.query == i && takesQuery ve.2)).bind
    (fun ve => matchColumn ve.1 ve.2))

def stepGap (opening extension : ℚ) (v : Vertex) : Move → ℚ
  | .paired => 0
  | .insert => if v.last = .insert then -extension else -opening
  | .delete => if v.last = .delete then -extension else -opening

def emission {α : Type} (profile : ℕ → α → ℚ) (letter : α) : Option ℕ → ℚ
  | none => 0
  | some j => profile j letter

def gapScore (opening extension : ℚ) (path : Path) : ℚ :=
  ((walk start path).map (fun ve => stepGap opening extension ve.1 ve.2)).sum

def pathScore {α : Type} (profile : ℕ → α → ℚ) (opening extension : ℚ)
    (row : ℕ → α) (path : Path) : ℚ :=
  ((walk start path).map (fun ve => stepGap opening extension ve.1 ve.2 +
    emission profile (row ve.1.query) (matchColumn ve.1 ve.2))).sum

def changes {α : Type} [DecidableEq α] (first stop : ℕ) (x y : ℕ → α) : ℕ :=
  ((Finset.range (stop - first)).filter (fun d => x (first + d) ≠ y (first + d))).card

def validDecision (n m : ℕ) : Decision → Prop
  | none => True
  | some p => complete n m p

def decisionMatches (i j : ℕ) : Decision → Prop
  | none => False
  | some p => matched p i j

def decisionScore {α : Type} (profile : ℕ → α → ℚ) (opening extension reject : ℚ)
    (row : ℕ → α) : Decision → ℚ
  | none => reject
  | some p => pathScore profile opening extension row p

def omittedGains {α : Type} [DecidableEq α]
    (n m t i j : ℕ) (profile : ℕ → α → ℚ) (opening extension reject : ℚ)
    (x : ℕ → α) (reference : Path) : Set ℚ :=
  {g | ∃ y d, changes 0 n x y ≤ t ∧ validDecision n m d ∧ ¬decisionMatches i j d ∧
    g = decisionScore profile opening extension reject y d - pathScore profile opening extension y reference}

def edgeDelta {α : Type} (profile : ℕ → α → ℚ) (opening extension : ℚ)
    (reference : Path) (letter : α) (v : Vertex) (move : Move) : ℚ :=
  stepGap opening extension v move +
    if takesQuery move then
      emission profile letter (matchColumn v move) - emission profile letter (targetOf reference v.query)
    else 0

def partialGain {α : Type} (profile : ℕ → α → ℚ) (opening extension : ℚ)
    (reference : Path) (y : ℕ → α) (v : Vertex) (path : Path) : ℚ :=
  ((walk v path).map (fun ve =>
    edgeDelta profile opening extension reference (y ve.1.query) ve.1 ve.2)).sum

def budgetedSegmentGains {α : Type} [DecidableEq α]
    (n m budget : ℕ) (profile : ℕ → α → ℚ) (opening extension : ℚ)
    (reference : Path) (x : ℕ → α) (a b : Vertex) : Set ℚ :=
  {g | ∃ p y, segment n m a b p ∧ changes a.query b.query x y ≤ budget ∧
    g = partialGain profile opening extension reference y a p}

def cutGains {α : Type} [DecidableEq α]
    (n m t i j : ℕ) (profile : ℕ → α → ℚ) (opening extension reject : ℚ)
    (x : ℕ → α) (reference : Path) : Set ℚ :=
  {g | ∃ y, changes 0 n x y ≤ t ∧
    g = reject - pathScore profile opening extension y reference} ∪
  {g | ∃ (v : Vertex) (move last : Move) (letter : α) (leftBudget rightBudget : ℕ) (left right : ℚ),
    v.query = i ∧ takesQuery move ∧ matchColumn v move ≠ some j ∧
    leftBudget + (if letter = x i then 0 else 1) + rightBudget ≤ t ∧
    left ∈ budgetedSegmentGains n m leftBudget profile opening extension reference x start v ∧
    right ∈ budgetedSegmentGains n m rightBudget profile opening extension reference x (step v move) ⟨n, m, last⟩ ∧
    g = left + edgeDelta profile opening extension reference letter v move + right -
      gapScore opening extension reference}

inductive Column
  | backbone (j : ℕ)
  | owned (owner position : ℕ)
  deriving DecidableEq

abbrev PrivateRows := List (ℕ × List (ℕ × ℕ))

def columnsAt (m slot : ℕ) (rows : PrivateRows) : List Column :=
  (rows.flatMap fun entry =>
    ((entry.2.filter (fun cell => cell.1 == slot)).map (fun cell => .owned entry.1 cell.2))) ++
  (if slot < m then [.backbone slot] else [])

def overlay (m : ℕ) (rows : PrivateRows) : List Column :=
  (List.range (m + 1)).flatMap (fun slot => columnsAt m slot rows)

def retained (keep : ℕ → Bool) : Column → Bool
  | .backbone _ => true
  | .owned owner _ => keep owner

end RobustRetainedRows
