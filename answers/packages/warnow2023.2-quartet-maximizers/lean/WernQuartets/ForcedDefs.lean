module
public import WernQuartets.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets.Masked

abbrev Data := List (ℕ × ℕ)

def other (n A : ℕ) : ℕ := (2 ^ n - 1) ^^^ A

def representative (n A : ℕ) : ℕ := min A (other n A)

/-- Port masks in cyclic order, starting at taxon 0. -/
def ports : List ℕ := [1, 12, 16, 32, 64, 384, 1536, 2]

/-- Cherry edges and the interior spine of the caterpillar starting at port r. -/
def edges (r : Fin 8) : List ℕ :=
  [12, 384, 1536].map (representative 11) ++
    (List.range 5).map fun i => representative 11 (((ports.rotate r.val).take (i + 2)).sum)

def pairs (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun i => (List.range i).map fun j => 2 ^ i + 2 ^ j

def quartets (n : ℕ) : Data :=
  (pairs n).flatMap fun a =>
    ((pairs n).filter fun b => a < b && (a &&& b) == 0).map fun b => (a, b)

def agrees (A : ℕ) (q : ℕ × ℕ) : Bool :=
  ((A &&& q.1) == q.1 && (A &&& q.2) == 0) ||
  ((A &&& q.1) == 0 && (A &&& q.2) == q.2)

def disagrees (A : ℕ) (q : ℕ × ℕ) : Bool :=
  (A &&& q.1) != 0 && (A &&& q.1) != q.1 &&
  (A &&& q.2) != 0 && (A &&& q.2) != q.2

def input : Data :=
  (quartets 11).filter fun q => (edges 0 ++ edges 1 ++ edges 7).any fun e => agrees e q

def atLeastThree (A : ℕ) (q : ℕ × ℕ) : Bool :=
  ((A &&& q.1) == q.1 && (A &&& q.2) != 0) ||
  ((A &&& q.2) == q.2 && (A &&& q.1) != 0)

def replaceOutside (A dummy p : ℕ) : ℕ :=
  if (A &&& p) = p then p else (A &&& p) ||| dummy

/-- Taxa 0 through 6 with the other side of the cut represented by bit 7. -/
def childInput : Data :=
  (input.filter (atLeastThree 127)).map fun q =>
    let p := replaceOutside 127 128 q.1
    let r := replaceOutside 127 128 q.2
    (min p r, max p r)

def childData (deduplicate : Bool) : Data :=
  if deduplicate then childInput.eraseDups else childInput

def childEdges (r : Fin 8) : List ℕ :=
  ((edges r).flatMap fun e => [e, other 11 e]).filter fun a =>
    (a &&& 127) == a && a != 127

def score (Q : Data) (A : ℕ) : ℤ :=
  let s := Q.countP (agrees A)
  let v := Q.countP (disagrees A)
  (s : ℤ) - v

def atLeastTwo (A : ℕ) : Bool := (A &&& (A - 1)) != 0

def moves (n A locked : ℕ) : List ℕ :=
  ((List.range n).map fun i => 2 ^ i).filter fun x =>
    (x &&& locked) == 0 && atLeastTwo (A ^^^ x) && atLeastTwo (other n (A ^^^ x))

/-- A full pass choosing any maximal gain, with no secondary tie constraint. -/
def Legal (n : ℕ) (Q : Data) : ℕ → ℕ → List ℕ → Prop
  | A, locked, [] => moves n A locked = []
  | A, locked, x :: xs =>
    x ∈ moves n A locked ∧
    (∀ y ∈ moves n A locked, score Q (A ^^^ y) ≤ score Q (A ^^^ x)) ∧
    Legal n Q (A ^^^ x) (locked ||| x) xs

def ImprovesBy (Q : Data) (A : ℕ) (xs : List ℕ) (k : ℕ) : Prop :=
  ∃ j, 1 ≤ j ∧ j ≤ k ∧ j ≤ xs.length ∧
    score Q A < score Q ((xs.take j).foldl (· ^^^ ·) A)

def Stationary (n : ℕ) (Q : Data) (A : ℕ) : Prop :=
  ∃ xs, Legal n Q A 0 xs ∧ ¬ ImprovesBy Q A xs xs.length

end WernQuartets.Masked
