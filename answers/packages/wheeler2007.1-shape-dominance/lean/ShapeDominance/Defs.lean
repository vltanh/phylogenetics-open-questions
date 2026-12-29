import Mathlib

namespace ShapeDominance
noncomputable section

inductive Mode where
  | left
  | right
  | both
  deriving DecidableEq, Repr

abbrev Path := List Mode
abbrev Profile (rows : ℕ) := Fin rows → ℕ → Bool
abbrev Pair (r s : ℕ) := Fin r × Fin s
abbrev Shape (r s : ℕ) := Pair r s → Mode

def Mode.leftStep : Mode → ℕ
  | .right => 0
  | _ => 1

def Mode.rightStep : Mode → ℕ
  | .left => 0
  | _ => 1

def leftWidth (p : Path) : ℕ := (p.map Mode.leftStep).sum
def rightWidth (p : Path) : ℕ := (p.map Mode.rightStep).sum

def validPath (p : Path) (m n : ℕ) : Prop :=
  leftWidth p = m ∧ rightWidth p = n

structure Costs (r s : ℕ) where
  step : Pair r s → ℕ → ℕ → Mode → Mode → ℝ
  finish : Pair r s → ℕ → ℕ → Mode → ℝ

def splitCosts {r s : ℕ}
    (base opening closing : Pair r s → ℕ → ℕ → Mode → ℝ) : Costs r s where
  step p i j old event :=
    base p i j event
      + (if old ≠ event ∧ old ≠ .both then closing p i j old else 0)
      + (if old ≠ event ∧ event ≠ .both then opening p i j event else 0)
  finish p i j old := if old ≠ .both then closing p i j old else 0

def eventOf (left right : Bool) : Option Mode :=
  match left, right with
  | true, true => some .both
  | true, false => some .left
  | false, true => some .right
  | false, false => none

def project {r s : ℕ} (A : Profile r) (B : Profile s) (p : Pair r s) :
    ℕ → ℕ → Path → Path
  | _, _, [] => []
  | i, j, move :: rest =>
      let event := eventOf
        ((move.leftStep == 1) && A p.1 i)
        ((move.rightStep == 1) && B p.2 j)
      let future := project A B p (i + move.leftStep) (j + move.rightStep) rest
      match event with
      | none => future
      | some e => e :: future

def residueCount {r : ℕ} (A : Profile r) (u : Fin r) (i : ℕ) : ℕ :=
  ((List.range i).filter (A u)).length

def projectedCost {r s : ℕ} (c : Costs r s) (p : Pair r s) :
    ℕ → ℕ → Mode → Path → ℝ
  | i, j, old, [] => c.finish p i j old
  | i, j, old, e :: rest =>
      c.step p i j old e
        + projectedCost c p (i + e.leftStep) (j + e.rightStep) e rest

def suffixCost {r s : ℕ} (A : Profile r) (B : Profile s) (c : Costs r s)
    (shape : Shape r s) (i j : ℕ) (w : Path) : ℝ :=
  ∑ p : Pair r s, projectedCost c p (residueCount A p.1 i) (residueCount B p.2 j)
    (shape p) (project A B p i j w)

def delta {r s : ℕ} (A : Profile r) (B : Profile s) (c : Costs r s)
    (u v : Shape r s) (i j : ℕ) (p : Pair r s) (event : Mode) : ℝ :=
  c.step p (residueCount A p.1 i) (residueCount B p.2 j) (u p) event
    - c.step p (residueCount A p.1 i) (residueCount B p.2 j) (v p) event

def terminalDelta {r s : ℕ} (A : Profile r) (B : Profile s) (c : Costs r s)
    (u v : Shape r s) (i j : ℕ) (p : Pair r s) : ℝ :=
  c.finish p (residueCount A p.1 i) (residueCount B p.2 j) (u p)
    - c.finish p (residueCount A p.1 i) (residueCount B p.2 j) (v p)

def firstExcess {r s : ℕ} (A : Profile r) (B : Profile s) (c : Costs r s)
    (u v : Shape r s) (i j : ℕ) (w : Path) : ℝ :=
  ∑ p : Pair r s,
    match (project A B p i j w).head? with
    | none => terminalDelta A B c u v i j p
    | some e => delta A B c u v i j p e

def nextColumn {r : ℕ} (A : Profile r) (row : Fin r) (i m : ℕ) : Option ℕ :=
  ((List.range (m - i)).map (i + ·)).find? (A row)

def differing {r s : ℕ} (u v : Shape r s) : List (Pair r s) :=
  (Finset.univ.toList).filter (fun p => decide (u p ≠ v p))

def anchorColumns {Row : Type} (next : Row → Option ℕ) (rows : List Row) : List ℕ :=
  ((rows.filterMap next).eraseDups).mergeSort (fun a b => decide (a ≤ b))

def rank (anchors : List ℕ) (col : Option ℕ) : ℕ :=
  match col with
  | none => anchors.length + 1
  | some k => 1 + (anchors.filter (fun h => decide (h < k))).length

structure AnchorPair where
  x : ℕ
  y : ℕ
  excess : Mode → ℝ

structure Grid where
  a : ℕ
  b : ℕ
  terminal : ℝ
  entries : List AnchorPair

def compress {r s : ℕ} (A : Profile r) (B : Profile s) (c : Costs r s)
    (u v : Shape r s) (i j m n : ℕ) : Grid :=
  let pairs := differing u v
  let nextA := fun row => nextColumn A row i m
  let nextB := fun row => nextColumn B row j n
  let a := anchorColumns nextA (pairs.map Prod.fst)
  let b := anchorColumns nextB (pairs.map Prod.snd)
  { a := a.length
    b := b.length
    terminal := ((pairs.filter (fun p => (nextA p.1).isNone && (nextB p.2).isNone)).map
      (terminalDelta A B c u v i j)).sum
    entries := pairs.map fun p =>
      ⟨rank a (nextA p.1), rank b (nextB p.2), delta A B c u v i j p⟩ }

def Grid.horizontal (g : Grid) (x k : ℕ) : ℝ :=
  (g.entries.map fun p => if p.x = x ∧ k < p.y then p.excess .left else 0).sum

def Grid.vertical (g : Grid) (h y : ℕ) : ℝ :=
  (g.entries.map fun p => if p.y = y ∧ h < p.x then p.excess .right else 0).sum

def Grid.simultaneous (g : Grid) (x y : ℕ) : ℝ :=
  (g.entries.map fun p => if p.x = x ∧ p.y = y then p.excess .both else 0).sum

def Grid.weight (g : Grid) (move : Mode) (x y : ℕ) : ℝ :=
  match move with
  | .left => g.horizontal x y
  | .right => g.vertical x y
  | .both => g.horizontal x y + g.vertical x y + g.simultaneous x y

def Grid.pathWeight (g : Grid) : ℕ → ℕ → Path → ℝ
  | _, _, [] => 0
  | i, j, move :: rest =>
      let x := i + move.leftStep
      let y := j + move.rightStep
      g.weight move x y + g.pathWeight x y rest

/-- Longest path recurrence, with only the available incoming edges. -/
def Grid.best (g : Grid) (x y : ℕ) : ℝ :=
  match x, y with
  | 0, 0 => 0
  | x + 1, 0 => g.best x 0 + g.horizontal (x + 1) 0
  | 0, y + 1 => g.best 0 y + g.vertical 0 (y + 1)
  | x + 1, y + 1 =>
      max (g.best x (y + 1) + g.horizontal (x + 1) (y + 1))
        (max (g.best (x + 1) y + g.vertical (x + 1) (y + 1))
          (g.best x y + g.weight .both (x + 1) (y + 1)))
termination_by x + y
decreasing_by all_goals omega

def Grid.independentBound (g : Grid) : ℝ :=
  g.terminal + (g.entries.map fun p =>
    if p.x ≤ g.a then
      if p.y ≤ g.b then max (p.excess .left) (max (p.excess .right) (p.excess .both))
      else p.excess .left
    else if p.y ≤ g.b then p.excess .right else 0).sum

def uniformGapCosts (r s : ℕ) (g h : ℝ) : Costs r s :=
  splitCosts (fun _ _ _ _ => 0) (fun _ _ _ _ => g) (fun _ _ _ _ => h)

def witnessProfile (q : ℕ) : Profile (q + q) :=
  fun row col => decide (col = 2 ∨ (col = 0 ∧ row.val < q) ∨ (col = 1 ∧ q ≤ row.val))

def witnessS : Path := [.right, .left, .left, .right]
def witnessT : Path := [.left, .right, .right, .left]

def finalShape {r s : ℕ} (A : Profile r) (B : Profile s) (path : Path) : Shape r s :=
  fun p => ((project A B p 0 0 path).getLast?).getD .both

def prefixCost {r s : ℕ} (A : Profile r) (B : Profile s) (c : Costs r s)
    (path : Path) : ℝ :=
  let noTerminal : Costs r s := { c with finish := fun _ _ _ _ => 0 }
  suffixCost A B noTerminal (fun _ => .both) 0 0 path

end
end ShapeDominance
