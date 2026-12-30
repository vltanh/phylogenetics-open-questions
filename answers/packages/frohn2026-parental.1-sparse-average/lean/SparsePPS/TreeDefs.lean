module

public import SparsePPS.HeightDefs

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

inductive Tree (q : ℕ)
  | tip (state : Fin q)
  | stem (child : Tree q)
  | fork (left right : Tree q)

variable {q : ℕ}

def states : Tree q → Finset (Fin q)
  | .tip a => {a}
  | .stem t => states t
  | .fork l r =>
      if Disjoint (states l) (states r) then states l ∪ states r else states l ∩ states r

def fitch : Tree q → ℕ
  | .tip _ => 0
  | .stem t => fitch t
  | .fork l r => fitch l + fitch r + if Disjoint (states l) (states r) then 1 else 0

structure Belief (q : ℕ) where
  val : Fin q → ℚ
  nonneg : ∀ a, 0 ≤ val a
  total : ∑ a, val a = 1

def pureState (a : Fin q) : Belief q where
  val b := if a = b then 1 else 0
  nonneg _ := by split <;> norm_num
  total := by simp

def variation (p r : Belief q) := ∑ a, positive (r.val a - p.val a)

inductive Relaxed : Tree q → Belief q → ℚ → Prop
  | tip (a : Fin q) : Relaxed (.tip a) (pureState a) 0
  | stem {t p c} (z : Belief q) (h : Relaxed t p c) :
      Relaxed (.stem t) z (c + variation z p)
  | fork {l r p p' c c'} (z : Belief q) (h : Relaxed l p c) (g : Relaxed r p' c') :
      Relaxed (.fork l r) z (c + variation z p + (c' + variation z p'))

inductive Backtrack : Tree q → Fin q → ℕ → Prop
  | tip (a : Fin q) : Backtrack (.tip a) a 0
  | stem {t a c} (h : Backtrack t a c) : Backtrack (.stem t) a c
  | fork {l r a b x c d} (h : Backtrack l a c) (g : Backtrack r b d)
      (hx : x ∈ states (.fork l r)) (hl : x ∈ states l → a = x)
      (hr : x ∈ states r → b = x) :
      Backtrack (.fork l r) x (c + d + ((if a = x then 0 else 1) + (if b = x then 0 else 1)))

def pairing : Tree q → ℕ × Option (Fin q)
  | .tip a => (0, some a)
  | .stem t => pairing t
  | .fork l r =>
    let L := pairing l
    let R := pairing r
    match L.2, R.2 with
    | some a, some b => (L.1 + R.1 + if a = b then 0 else 1, none)
    | none, t | t, none => (L.1 + R.1, t)


end SparsePPS
