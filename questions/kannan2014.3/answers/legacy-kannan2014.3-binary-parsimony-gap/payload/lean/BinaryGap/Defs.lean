import Mathlib
namespace BinaryGap
def d (x y : Bool) : ℕ := if x = y then 0 else 1

def hard {r : ℕ} (c : ℕ) (a b : Fin r → ℕ) : ℕ :=
  c + ∑ i, (a i + b i)
def soft {r : ℕ} (c : ℕ) (a b : Fin r → ℕ) : ℕ :=
  c + ∑ i, min (a i) (b i)

-- Score minima are represented by attainment plus a universal lower bound.
def Optimal {X : Type*} (f : X → ℕ) (n : ℕ) : Prop :=
  (∃ x, f x = n) ∧ (∀ x, n ≤ f x)

structure Ladder (r : ℕ) where
  root : Bool
  p : Fin (r + 1) → Bool
  q : Fin (r + 1) → Bool
  u : Fin r → Bool
  v : Fin r → Bool
  h : Fin r → Bool

def rootCost {r : ℕ} (x : Ladder r) :=
  d false (x.p 0) + d (x.p 0) x.root +
  d x.root (x.q 0) + d (x.q 0) true

def blockCost {r : ℕ} (x : Ladder r) (i : Fin r) :=
  d false (x.p i.succ) + d (x.p i.succ) (x.u i) +
  d (x.v i) (x.q i.succ) + d (x.q i.succ) true +
  d (x.p i.castSucc) (x.u i) + d (x.q i.castSucc) (x.v i) +
  d (x.h i) false

def fixedCost {r : ℕ} (x : Ladder r) :=
  rootCost x + (∑ i, blockCost x i) +
  d (x.p (Fin.last r)) false + d (x.q (Fin.last r)) true

def ladderHard {r : ℕ} (x : Ladder r) :=
  hard (fixedCost x) (fun i => d (x.u i) (x.h i)) (fun i => d (x.v i) (x.h i))
def ladderSoft {r : ℕ} (x : Ladder r) :=
  soft (fixedCost x) (fun i => d (x.u i) (x.h i)) (fun i => d (x.v i) (x.h i))

def witness (r : ℕ) : Ladder r :=
  ⟨false, fun _ => false, fun _ => true, fun _ => false, fun _ => true, fun _ => false⟩

-- Two-reticulation ladder without intermediate pendant anchors.
-- The nine states are root, p, q, u1, u2, v1, v2, h1, h2.
def smallFixed (z p q u1 u2 v1 v2 h1 h2 : Bool) :=
  d z p + d z q + d p false + d q true + d p u1 + d q v1 +
  d u1 u2 + d v1 v2 + d u2 false + d v2 true + d h1 false + d h2 false
def smallHard (z p q u1 u2 v1 v2 h1 h2 : Bool) :=
  smallFixed z p q u1 u2 v1 v2 h1 h2 +
  (d u1 h1 + d v1 h1) + (d u2 h2 + d v2 h2)
def smallSoft (z p q u1 u2 v1 v2 h1 h2 : Bool) :=
  smallFixed z p q u1 u2 v1 v2 h1 h2 +
  min (d u1 h1) (d v1 h1) + min (d u2 h2) (d v2 h2)
end BinaryGap
