import Mathlib

namespace HeightCount
open Polynomial

abbrev P := Polynomial ℚ

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: as => (a,a) :: ((as.map fun b => (a,b)) ++ pairs as)

inductive Tree where
  | leaf : Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq

def leaves : Tree → ℕ
  | .leaf => 1
  | .fork a b => leaves a + leaves b

def shapes : ℕ → List Tree
  | 0 => [.leaf]
  | h+1 => .leaf :: ((pairs (shapes h)).map fun p => .fork p.1 p.2)

noncomputable def gen (h : ℕ) (x : P) : P :=
  ((shapes h).map fun t => x ^ leaves t).sum

noncomputable def half : P := C (1/2 : ℚ)

noncomputable def F : ℕ → P → P
  | 0, x => x
  | h+1, x => x + half * F h x ^ 2 + half * F h (x^2)

abbrev Term := ℕ × List ℕ × ℚ

def choices (w : ℕ) : List Term :=
  [(w, [], 1), (0, [w,w], 1/2), (0, [2*w], 1/2)]

def combine (t u : Term) : Term :=
  (t.1 + u.1, t.2.1 ++ u.2.1, t.2.2 * u.2.2)

def expand : List ℕ → List Term
  | [] => [(0, [], 1)]
  | w::ws => (choices w).flatMap fun t => (expand ws).map (combine t)

noncomputable def value (h : ℕ) (x : P) (ws : List ℕ) : P :=
  (ws.map fun w => F h (x^w)).prod

noncomputable def termValue (h : ℕ) (x : P) (t : Term) : P :=
  C t.2.2 * x^t.1 * value h x t.2.1

def advance (t u : Term) : Term :=
  (t.1 + u.1, u.2.1, t.2.2 * u.2.2)

def histories : ℕ → List ℕ → List Term
  | 0, ws => [(0, ws, 1)]
  | h+1, ws => (expand ws).flatMap fun t =>
      (histories h t.2.1).map (advance t)

noncomputable def finish (x : P) (t : Term) : P :=
  C t.2.2 * x^(t.1+t.2.1.sum)

end HeightCount
