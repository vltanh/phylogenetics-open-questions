module
public import GlobalFlips.Defs
@[expose] public noncomputable section
namespace GlobalFlips
open Finset
open scoped Classical

variable {X : Type*} {n : ℕ}

def rises (F : Fin n → Equiv.Perm X) (v : X → ℤ) (x : X) :=
  ∑ i, if change F v x i = 1 then (1 : ℤ) else 0

structure Side where
  leaves : ℕ
  up : ℕ
  down : ℕ
  flat : ℕ
  b : ℕ
  c : ℕ
  e : ℕ
  total : leaves = up + down + flat
  stars : flat + b + 2 * e = 2 * c + e
  boundary : up > 0 → b + e > 0

structure Counts (n : ℕ) (weight score up down : ℤ) where
  red : Side
  blue : Side
  mixed : ℕ
  opposed : ℕ
  size : n = red.leaves + blue.leaves
  colour : weight = red.leaves
  plus : up = (red.up : ℤ) + blue.up
  minus : down = (red.down : ℤ) + blue.down
  first : red.c + mixed = opposed + blue.down
  second : blue.c + mixed = opposed + red.down
  root : score + opposed = (red.c : ℤ) + blue.c + mixed

structure TreeData (F : Fin n → Equiv.Perm X) (w v : X → ℤ) : Prop where
  pos : ∀ x, 0 ≤ v x
  lip : ∀ x i, -1 ≤ change F v x i ∧ change F v x i ≤ 1
  counts : ∀ x, 0 < v x → Nonempty (Counts n (w x) (v x) (rises F v x) (falls F v x))
  constant : ∀ x, v x = 0 → ∀ i, change F v x i = 1

def active (t s : X → ℤ) (x : X) := t x = 1 ∧ 2 ≤ s x

def mark (t s : X → ℤ) (x : X) : ℤ := if active t s x then 1 else 0

def balanced (n : ℕ) (w : X → ℤ) (x : X) := n = 9 ∧ (w x = 4 ∨ w x = 5)

structure Input [Fintype X] (F : Fin n → Equiv.Perm X) (w t s : X → ℤ) : Prop where
  inv : ∀ i x, F i (F i x) = x
  left : TreeData F w t
  right : TreeData F w s
  base : ∀ x, t x = 0 → s x = 0
  split : ∃ x, active t s x
  equal : ∀ j, shortfall t j = shortfall s j
  separation : ∀ x, t x = 2 → ∀ i j, i ≠ j → active t s (F i x) →
    active t s (F j x) → w (F i x) + 2 = w (F j x) ∨ w (F j x) + 2 = w (F i x)

def bonus (t s : X → ℤ) (x y : X) :=
  if active t s x ∧ s x = 2 ∧ s y < 2 then (1 : ℤ) else 0

def charge (t s : X → ℤ) (x y : X) := upstream t s 1 x y + bonus t s x y

def residual (t s : X → ℤ) (x : X) := gain t s 1 x - mark t s x

end GlobalFlips
