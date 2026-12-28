import Mathlib

namespace Tams

/-- An input source tree x,a|b is represented by the directed arc a→b. -/
structure Arc (n : ℕ) where
  src : Fin n
  dst : Fin n
  distinct : src ≠ dst

/-- The rank of the attachment vertex on the x-spine (smaller is closer to x);
side distinguishes off-spine children at the same attachment vertex. -/
structure View (n : ℕ) where
  rank : Fin n → ℕ
  side : Fin n → ℕ

def loss {n : ℕ} (v : View n) (e : Arc n) : ℕ :=
  if v.rank e.src < v.rank e.dst then 0
  else if v.rank e.dst < v.rank e.src then 2
  else if v.side e.src = v.side e.dst then 2 else 1

def backward {n : ℕ} (r : Fin n → ℕ) (e : Arc n) : ℕ :=
  if r e.src < r e.dst then 0 else 1

def totalLoss {n : ℕ} (v : View n) : List (Arc n) → ℕ
  | [] => 0
  | e :: es => loss v e + totalLoss v es

def backCount {n : ℕ} (r : Fin n → ℕ) : List (Arc n) → ℕ
  | [] => 0
  | e :: es => backward r e + backCount r es

def low {n : ℕ} (a : Fin n) : ℕ := a.val
def high {n : ℕ} (a : Fin n) : ℕ := n - a.val
def refine {n : ℕ} (r k : Fin n → ℕ) (a : Fin n) : ℕ :=
  r a * (n + 1) + k a

end Tams
