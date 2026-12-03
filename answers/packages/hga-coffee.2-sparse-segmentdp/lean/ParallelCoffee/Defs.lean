import Mathlib

set_option autoImplicit false

namespace ParallelCoffee

open scoped BigOperators

abbrev Cell := ℕ × ℕ
abbrev Grid := ℕ → ℕ → ℕ

def Before (a b : Cell) : Prop := a.1 < b.1 ∧ a.2 < b.2

def Increasing (C : List Cell) : Prop := C.Pairwise Before

def PositiveIn (s : Grid) (i j : ℕ) (C : List Cell) : Prop :=
  ∀ p ∈ C, 1 ≤ p.1 ∧ p.1 ≤ i ∧ 1 ≤ p.2 ∧ p.2 ≤ j ∧ 0 < s p.1 p.2

def ChainScore (s : Grid) (C : List Cell) : ℕ :=
  (C.map fun p => s p.1 p.2).sum

def EqTwo (s F : Grid) : Prop :=
  (∀ i, F i 0 = 0) ∧ (∀ j, F 0 j = 0) ∧
    ∀ i j, F (i + 1) (j + 1) = max (F i (j + 1)) (max (F (i + 1) j)
      (F i j + s (i + 1) (j + 1)))

def Candidate (s F : Grid) (i j p q : ℕ) : Prop :=
  1 ≤ p ∧ p ≤ i ∧ 1 ≤ q ∧ q ≤ j ∧ 0 < s p q ∧
    F (p - 1) (q - 1) + s p q = F i j

def Earliest (s F : Grid) (i j p q : ℕ) : Prop :=
  Candidate s F i j p q ∧
    ∀ a b, Candidate s F i j a b → p < a ∨ (p = a ∧ q ≤ b)

inductive Move where
  | takeLeft
  | takeRight
  | pair
deriving DecidableEq

inductive DenseTrace (F : Grid) : ℕ → ℕ → List Move → Prop
  | zero : DenseTrace F 0 0 []
  | up {i j : ℕ} {path : List Move} (h : DenseTrace F i j path)
      (tie : F (i + 1) j = F i j) :
      DenseTrace F (i + 1) j (path ++ [.takeLeft])
  | left {i j : ℕ} {path : List Move} (h : DenseTrace F i j path)
      (higher : 0 < i → F i (j + 1) ≠ F (i - 1) (j + 1))
      (tie : F i (j + 1) = F i j) :
      DenseTrace F i (j + 1) (path ++ [.takeRight])
  | diag {i j : ℕ} {path : List Move} (h : DenseTrace F i j path)
      (higherUp : F (i + 1) (j + 1) ≠ F i (j + 1))
      (higherLeft : F (i + 1) (j + 1) ≠ F (i + 1) j) :
      DenseTrace F (i + 1) (j + 1) (path ++ [.pair])

inductive SparseTrace (s F : Grid) : ℕ → ℕ → List Move → Prop
  | zero {i j : ℕ} (h : F i j = 0) :
      SparseTrace s F i j (List.replicate j .takeRight ++ List.replicate i .takeLeft)
  | diag {i j p q : ℕ} {path : List Move} (h : SparseTrace s F p q path)
      (early : Earliest s F i j (p + 1) (q + 1)) :
      SparseTrace s F i j
        (path ++ [.pair] ++ List.replicate (j - (q + 1)) .takeRight ++
         List.replicate (i - (p + 1)) .takeLeft)

abbrev Column (n : ℕ) := Fin n → ℕ
abbrev Weights (n : ℕ) := Fin n → Fin n → ℤ
abbrev Support (n : ℕ) := Fin n → ℕ → Fin n → ℕ → Bool

def NumColumn {n : ℕ} (w : Weights n) (lib : Support n) (c : Column n) : ℤ :=
  ∑ i, ∑ j, if i < j ∧ c i ≠ 0 ∧ c j ≠ 0 ∧ lib i (c i) j (c j) = true then w i j else 0

def DenColumn {n : ℕ} (w : Weights n) (c : Column n) : ℤ :=
  ∑ i, ∑ j, if i < j ∧ (c i ≠ 0 ∨ c j ≠ 0) then w i j else 0

def DegreeDen {n : ℕ} (w : Weights n) (c : Column n) : ℤ :=
  (∑ i, if c i ≠ 0 then (∑ j, w i j) else 0) -
    (∑ i, ∑ j, if i < j ∧ c i ≠ 0 ∧ c j ≠ 0 then w i j else 0)

def Totals {n : ℕ} (w : Weights n) (lib : Support n) (A : List (Column n)) : ℤ × ℤ :=
  ((A.map (NumColumn w lib)).sum, (A.map (DenColumn w)).sum)

def Ungapped {n : ℕ} (A : List (Column n)) (i : Fin n) : List ℕ :=
  (A.map fun c => c i).filter (· != 0)

structure Trial (α : Type*) where
  crossover : Option α
  shuffle : Option α
  segment : Option α

def Admit {α : Type*} [DecidableEq α] (capacity : ℕ) (pool : List α) :
    Option α → List α
  | none => pool
  | some x => if pool.length < capacity ∧ x ∉ pool then pool ++ [x] else pool

def Step {α : Type*} [DecidableEq α] (capacity : ℕ)
    (pool : List α) (t : Trial α) : List α :=
  let crossed := Admit capacity pool t.crossover
  let shuffled := if crossed.length > pool.length then Admit capacity crossed t.shuffle else crossed
  Admit capacity shuffled t.segment

end ParallelCoffee
