module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace YuleBalance

noncomputable section

inductive PlaneTree where
  | leaf
  | fork (left right : PlaneTree)
  deriving DecidableEq

namespace PlaneTree

def leaves : PlaneTree → ℕ
  | .leaf => 1
  | .fork left right => leaves left + leaves right

def height : PlaneTree → ℕ
  | .leaf => 0
  | .fork left right => 1 + max (height left) (height right)

def probability : PlaneTree → ℝ
  | .leaf => 1
  | .fork left right =>
    probability left * probability right / (((leaves left + leaves right : ℕ) : ℝ) - 1)

def shapesAux : ℕ → ℕ → List PlaneTree
  | 0, _ => []
  | _ + 1, 0 => []
  | _ + 1, 1 => [.leaf]
  | fuel + 1, n + 2 =>
    (List.range (n + 1)).flatMap fun k =>
      (shapesAux fuel (k + 1)).flatMap fun left =>
        (shapesAux fuel (n + 1 - k)).map fun right => .fork left right

def shapes (n : ℕ) : List PlaneTree := shapesAux n n

def addToll (b : PlaneTree → ℝ) : PlaneTree → ℝ
  | .leaf => b .leaf
  | .fork left right => b (.fork left right) + addToll b left + addToll b right

end PlaneTree

def expectation (n : ℕ) (f : PlaneTree → ℝ) : ℝ :=
  ((PlaneTree.shapes n).map fun t => t.probability * f t).sum

def mean (b : PlaneTree → ℝ) (n : ℕ) : ℝ := expectation n (PlaneTree.addToll b)

def variance (b : PlaneTree → ℝ) (n : ℕ) : ℝ :=
  expectation n (fun t => (t.addToll b - mean b n) ^ 2)

def daughterCentered (b : PlaneTree → ℝ) : PlaneTree → ℝ
  | .leaf => 0
  | .fork left right => left.addToll b - mean b left.leaves +
      (right.addToll b - mean b right.leaves)

def innovation (b : PlaneTree → ℝ) (n : ℕ) : ℝ :=
  expectation n fun t =>
    let left := daughterCentered b t
    let right := t.addToll b - mean b n - left
    right ^ 2 + 2 * left * right

def meanSlope (b : PlaneTree → ℝ) : ℝ :=
  2 * ∑' n : ℕ, expectation n b / ((n : ℝ) * (n + 1))

def varianceSlope (b : PlaneTree → ℝ) : ℝ :=
  2 * ∑' n : ℕ, innovation b n / ((n : ℝ) * (n + 1))

def isBoundedToll (b : PlaneTree → ℝ) : Prop :=
  b .leaf = 0 ∧ ∃ C : ℝ, ∀ t, |b t| ≤ C

def bOneToll (t : PlaneTree) : ℝ := 1 / (t.height : ℝ)

def ordinaryToll (i j : ℕ) : ℝ :=
  let n := i + j
  let least := (n + 1) / 2
  if n < 4 then 0 else (((max i j : ℕ) : ℝ) - least) / ((n : ℝ) - 1 - least)

def primeFactor (n : ℕ) : ℝ := if n % 2 = 0 then ((n : ℝ) - 1) / n else 1

def primeToll (i j : ℕ) : ℝ := primeFactor (i + j) * ordinaryToll i j

def eligibleToll (i j : ℕ) : ℝ := if i + j < 4 then 0 else 1

def weightedToll (i j : ℕ) : ℝ :=
  eligibleToll i j * primeFactor (i + j) * (if i = j then 2 else 1)

def tolls : Fin 5 → PlaneTree → ℝ
  | 0, t => bOneToll t
  | _, .leaf => 0
  | 1, .fork a b => ordinaryToll a.leaves b.leaves
  | 2, .fork a b => primeToll a.leaves b.leaves
  | 3, .fork a b => eligibleToll a.leaves b.leaves
  | _, .fork a b => weightedToll a.leaves b.leaves

def linearToll (u : Fin 5 → ℝ) (t : PlaneTree) : ℝ :=
  ∑ i, u i * tolls i t

def rates (t : PlaneTree) : Fin 4 → ℝ
  | 0 => (t.addToll (tolls 0) - bOneToll t) / t.leaves
  | 1 => t.addToll (tolls 1) / t.addToll (tolls 3)
  | 2 => t.addToll (tolls 2) / t.addToll (tolls 3)
  | _ => t.addToll (tolls 2) / t.addToll (tolls 4)

def rateCenter : Fin 4 → ℝ
  | 0 => meanSlope (tolls 0)
  | 1 => 2 * Real.log 2 - 5 / 6
  | _ => 1 / 2

/-- The path from a selected fringe root to the root of the full tree. -/
inductive Context where
  | hole
  | left (rest : Context) (right : PlaneTree)
  | right (left : PlaneTree) (rest : Context)

def Context.fill : Context → PlaneTree → PlaneTree
  | .hole, t => t
  | .left c r, t => .fork (c.fill t) r
  | .right l c, t => .fork l (c.fill t)

def replacements : Fin 6 → PlaneTree :=
  let o := PlaneTree.leaf
  let d := PlaneTree.fork o o
  let e := PlaneTree.fork d o
  let a := PlaneTree.fork d d
  let h := PlaneTree.fork a d
  let j := PlaneTree.fork a o
  let l := PlaneTree.fork e o
  ![.fork (.fork h o) o, .fork (.fork j d) o, .fork (.fork j o) d,
    .fork (.fork (.fork e e) o) o, .fork (.fork (.fork e d) d) o, .fork (.fork l e) o]

def replacementScores : Fin 6 → Fin 5 → ℝ :=
  ![![257/60, 5/2, 55/24, 4, 101/24], ![257/60, 5/2, 19/8, 4, 35/8],
    ![257/60, 8/3, 29/12, 4, 101/24], ![227/60, 2, 15/8, 3, 85/24],
    ![257/60, 3/2, 11/8, 3, 23/8], ![227/60, 2, 13/8, 3, 21/8]]

def boundedContinuous (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C

end

end YuleBalance
