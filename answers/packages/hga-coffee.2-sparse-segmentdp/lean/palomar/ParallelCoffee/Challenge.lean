import Mathlib

set_option autoImplicit false

namespace ParallelCoffeeChallenge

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


theorem positive_chain_optimum (s F : Grid) (h : EqTwo s F) (i j : ℕ) :
    (∃ C, Increasing C ∧ PositiveIn s i j C ∧ ChainScore s C = F i j) ∧
      (∀ C, Increasing C → PositiveIn s i j C → ChainScore s C ≤ F i j) := by
  sorry

theorem earliest_corner (s F : Grid) (h : EqTwo s F) (i j p q : ℕ)
    (positive : 0 < F i j) :
    Earliest s F i j p q ↔
      (1 ≤ p ∧ p ≤ i ∧ 1 ≤ q ∧ q ≤ j ∧
        F p j = F i j ∧ F (p - 1) j < F i j ∧
        F p q = F i j ∧ F p (q - 1) < F i j) := by
  sorry

theorem full_traceback (s F : Grid) (h : EqTwo s F) (i j : ℕ) (path : List Move) :
    DenseTrace F i j path ↔ SparseTrace s F i j path := by
  sorry

theorem denominator_degree {n : ℕ} (w : Weights n) (c : Column n)
    (symm : ∀ i j, w i j = w j i) (zero : ∀ i, w i i = 0) :
    DegreeDen w c = DenColumn w c := by
  sorry

theorem splice_totals {n : ℕ} (w : Weights n) (lib : Support n)
    (L X Y R : List (Column n)) (same : ∀ i, Ungapped X i = Ungapped Y i) :
    (∀ i, Ungapped (L ++ X ++ R) i = Ungapped (L ++ Y ++ R) i) ∧
    (Totals w lib (L ++ Y ++ R)).1 =
      (Totals w lib (L ++ X ++ R)).1 - (Totals w lib X).1 + (Totals w lib Y).1 ∧
    (Totals w lib (L ++ Y ++ R)).2 =
      (Totals w lib (L ++ X ++ R)).2 - (Totals w lib X).2 + (Totals w lib Y).2 := by
  sorry

theorem rejected_crossover {α : Type*} [DecidableEq α] (capacity : ℕ)
    (P : List α) (t : Trial α) (rejected : Admit capacity P t.crossover = P) :
    Step capacity P t = Admit capacity P t.segment := by
  sorry

theorem filled_absorbs {α : Type*} [DecidableEq α] (capacity : ℕ)
    (P : List α) (tape : List (Trial α)) (full : capacity ≤ P.length) :
    tape.foldl (Step capacity) P = P := by
  sorry

theorem ordered_replay {α : Type*} [DecidableEq α] (capacity : ℕ)
    (P : List α) (serial : List (Trial α)) (batches : List (List (Trial α)))
    (h : batches.flatten = serial) :
    batches.foldl (fun pop batch => batch.foldl (Step capacity) pop) P =
      serial.foldl (Step capacity) P := by
  sorry

theorem last_batch_bound (B r : ℕ) (hB : 0 < B) :
    r ≤ ((r + B - 1) / B) * B ∧ ((r + B - 1) / B) * B < r + B := by
  sorry

end ParallelCoffeeChallenge
