module

public import Mathlib

@[expose] public section

namespace ProfileGotoh

noncomputable def confidence (count rows : ℕ) : ℝ :=
  max ((count : ℝ) / (rows : ℝ)) (3 / 10)

noncomputable def columnScore {V : Type*} (f : V → V → ℝ)
    (countA rowsA countB rowsB : ℕ) (meanA meanB : V) : ℝ :=
  confidence countA rowsA * confidence countB rowsB * f meanA meanB

inductive Move
  | diag | left | right
  deriving DecidableEq

/-- Legal paths are built by appending a legal last move.
The empty path starts in the diagonal state. -/
inductive Path : Nat → Nat → Move → Type
  | empty : Path 0 0 .diag
  | diag {i j : Nat} {q : Move} : Path i j q → Path (i + 1) (j + 1) .diag
  | openLeft {i j : Nat} : Path i j .diag → Path (i + 1) j .left
  | extendLeft {i j : Nat} : Path i j .left → Path (i + 1) j .left
  | openRight {i j : Nat} : Path i j .diag → Path i (j + 1) .right
  | extendRight {i j : Nat} : Path i j .right → Path i (j + 1) .right

noncomputable def pathScore (s : Nat → Nat → ℝ) (g e : ℝ) {i j : Nat} {q : Move}
    (p : Path i j q) : ℝ :=
  match p with
  | .empty => 0
  | @Path.diag a b _ prev => pathScore s g e prev + s a b
  | .openLeft prev => pathScore s g e prev + g
  | .extendLeft prev => pathScore s g e prev + e
  | .openRight prev => pathScore s g e prev + g
  | .extendRight prev => pathScore s g e prev + e

noncomputable def optMax : List (Option ℝ) → Option ℝ
  | [] => none
  | none :: rest => optMax rest
  | some x :: rest => some (match optMax rest with
    | none => x
    | some y => max x y)

/-- Score-only form of the affine recurrence with none for unreachable states.
Input match entries are indexed by zero-based column indices. -/
noncomputable def table (s : Nat → Nat → ℝ) (g e : ℝ) :
    Nat → Nat → Move → Option ℝ
  | 0, 0, .diag => some 0
  | i + 1, j + 1, .diag =>
    (optMax [table s g e i j .diag, table s g e i j .left,
      table s g e i j .right]).map (· + s i j)
  | i + 1, j, .left =>
    optMax [(table s g e i j .diag).map (· + g),
      (table s g e i j .left).map (· + e)]
  | i, j + 1, .right =>
    optMax [(table s g e i j .diag).map (· + g),
      (table s g e i j .right).map (· + e)]
  | _, _, _ => none
termination_by i j _ => i + j
decreasing_by all_goals omega

def pathMoves {i j : Nat} {q : Move} (p : Path i j q) : List Move :=
  match p with
  | .empty => []
  | .diag prev => pathMoves prev ++ [.diag]
  | .openLeft prev => pathMoves prev ++ [.left]
  | .extendLeft prev => pathMoves prev ++ [.left]
  | .openRight prev => pathMoves prev ++ [.right]
  | .extendRight prev => pathMoves prev ++ [.right]

def popBit (xs : List Bool) : Bool × List Bool :=
  match xs with
  | [] => (false, [])
  | x :: rest => (x, rest)

/-- Project a word of profile moves to a pair of row masks.
Double-gap columns make no visible move. -/
def project : List Move → List Bool → List Bool → List Move
  | [], _, _ => []
  | move :: rest, a, b =>
    let (x, nextA) := if move = .right then (false, a) else popBit a
    let (y, nextB) := if move = .left then (false, b) else popBit b
    let projected := project rest nextA nextB
    match x, y with
    | false, false => projected
    | true, false => .left :: projected
    | false, true => .right :: projected
    | true, true => .diag :: projected

noncomputable def gapScore (g e : ℝ) (last : Move) : List Move → ℝ
  | [] => 0
  | move :: rest =>
    (if move = .diag then 0 else if move = last then e else g) + gapScore g e move rest

noncomputable def witnessScore (g e : ℝ) (moves : List Move) : ℝ :=
  let left := [[true, false, false], [true, true, true]]
  let right := [[true, false, true], [true, true, true]]
  (left.flatMap (fun a => right.map (fun b =>
    gapScore g e .diag (project moves a b)))).sum

def leftFirst : Path 3 2 .diag :=
  .diag (.diag (.openLeft .empty))

def diagFirst : Path 3 2 .diag :=
  .diag (.openLeft (.diag .empty))

end ProfileGotoh

open ProfileGotoh

namespace ProfileGotohChallenge

/-- Agreement with the profile–sequence score when the right column is a singleton. -/
theorem singleton_score {V : Type*} (f : V → V → ℝ)
    (count rows : ℕ) (meanA x : V) :
    columnScore f count rows 1 1 meanA x = confidence count rows * f meanA x := by
  sorry

/-- Table entries are exactly the maximal scores of paths with the indicated
prefix lengths and final move. None is equivalent to having no legal path there. -/
theorem affine_table_exact (s : Nat → Nat → ℝ) (g e : ℝ)
    (i j : Nat) (q : Move) :
    match table s g e i j q with
    | none => ¬ Nonempty (Path i j q)
    | some v => (∃ p : Path i j q, pathScore s g e p = v) ∧
        (∀ p : Path i j q, pathScore s g e p ≤ v) := by
  sorry

/-- The score-equality stopping condition certifies a true optimum. -/
theorem upper_path_certificate (s u : Nat → Nat → ℝ) (g e : ℝ)
    (bound : ∀ i j, s i j ≤ u i j) {m n : Nat} {q : Move} (p : Path m n q)
    (optimistic : ∀ (r : Move) (p' : Path m n r), pathScore u g e p' ≤ pathScore u g e p)
    (tight : pathScore s g e p = pathScore u g e p) :
    ∀ (r : Move) (p' : Path m n r), pathScore s g e p' ≤ pathScore s g e p := by
  sorry

/-- At the same state (3,2,diagonal), the two legal prefixes can have
different projected opening and extension charges for the next right move. -/
theorem projected_gap_witness (g e : ℝ) :
    witnessScore g e (pathMoves leftFirst ++ [.right]) -
      witnessScore g e (pathMoves leftFirst) = 2 * e + 2 * g ∧
    witnessScore g e (pathMoves diagFirst ++ [.right]) -
      witnessScore g e (pathMoves diagFirst) = e + 3 * g := by
  sorry

end ProfileGotohChallenge
