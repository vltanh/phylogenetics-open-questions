module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
@[expose] public noncomputable section
namespace RepeatSP
open Finset
open scoped Classical

structure Word where
  len : ℕ
  letter : ℕ → ℕ
  nonzero : ∀ x, x < len → letter x ≠ 0

structure Row (w : Word) (n : ℕ) where
  x : ℕ → ℕ
  p : ℕ → ℕ
  init : p 0 = 0
  last : p n = w.len
  step : ∀ c, c < n → p (c+1) = p c + if x c = 0 then 0 else 1
  read : ∀ c, c < n → x c ≠ 0 → x c = w.letter (p c)

abbrev Cost := ℕ → ℕ → ℕ

def erase (x : ℕ) := if x = 1 then 0 else x

structure GuardMetric (d : Cost) : Prop where
  zero : ∀ x, d x x = 0
  positive : ∀ x y, x ≠ y → 1 ≤ d x y
  projection : ∀ x y, d (erase x) (erase y) ≤ d x y

variable {I : Type} [Fintype I]

def column (d : Cost) (x : I → ℕ) := ∑ i, ∑ j, d (x i) (x j)

def total (d : Cost) {w : I → Word} {n : ℕ} (A : ∀ i, Row (w i) n) :=
  ∑ c ∈ range n, column d (fun i => (A i).x c)

def floorCost (d : Cost) (w : I → Word) (a : ℕ) : Prop :=
  ∀ n (A : ∀ i, Row (w i) n), a ≤ total d A

structure Tags where
  copies : ℕ
  len : ℕ
  q : ℕ
  bit : ℕ → ℕ → ℕ
  width : 0 < len
  pos : 0 < q
  symbols : ∀ j b, 2 ≤ bit j b
  unique : ∀ i j, i ≤ copies → j ≤ copies → (∀ b, b < len → bit i b = bit j b) → i = j

def slab (T : Tags) := 12*T.q
def stop (T : Tags) := slab T + T.len * slab T
def span (T : Tags) := stop T + slab T

/-- The marker at index j occupies the interval beginning at start j.
Zero is the gap and one is the separating letter. -/
structure Packed (T : Tags) (w u : Word) where
  start : ℕ → ℕ
  first : start 0 = 0
  last : start T.copies + span T = u.len
  next : ∀ j, j < T.copies → start (j+1) = start j + span T + w.len
  left : ∀ j, j ≤ T.copies → ∀ z, start j ≤ z → z < start j + slab T → u.letter z = 1
  right : ∀ j, j ≤ T.copies → ∀ z, start j + stop T ≤ z → z < start j + span T →
    u.letter z = 1
  code : ∀ j, j ≤ T.copies → ∀ b, b < T.len → ∀ z,
    start j + slab T + b * slab T ≤ z → z < start j + slab T + b * slab T + slab T →
    u.letter z = T.bit j b
  body : ∀ j, j < T.copies → ∀ z, z < w.len →
    erase (u.letter (start j + span T + z)) = w.letter z
  runs : ∀ z, z < u.len → u.letter z ≠ 1 → ∃ a b, a ≤ z ∧ z < b ∧
    (∀ y, a ≤ y → y < b → u.letter y ≠ 1) ∧
    (∀ y, b ≤ y → y < b + slab T → u.letter y = 1) ∧
    (b ≤ a + T.q ∨ ∃ j, j ≤ T.copies ∧ a = start j + slab T)

def bill (f : ℕ → ℕ) (a b : ℕ) := ∑ c ∈ Ico a b, f c

def tagLetter (T : Tags) (w : Word) (j a : ℕ) : ℕ :=
  if a < slab T then 1
  else if a < stop T then T.bit j ((a-slab T)/slab T)
  else if a < span T then 1 else w.letter (a-span T)

def stride (T : Tags) (w : Word) := span T + w.len

def coded (T : Tags) (w : Word) : Word where
  len := T.copies * stride T w + span T
  letter := fun z => tagLetter T w (z / stride T w) (z % stride T w)
  nonzero := by
    intro z _
    have p : 0 < stride T w := by
      unfold stride span slab
      have := T.pos
      omega
    unfold tagLetter
    split
    · decide
    split
    · have := T.symbols (z / stride T w) ((z % stride T w - slab T)/slab T)
      omega
    split
    · decide
    have le := Nat.mod_lt z p
    have eq : stride T w = span T + w.len := rfl
    exact w.nonzero _ (by omega)

end RepeatSP
