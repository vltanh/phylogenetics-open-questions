import ParallelCoffee.Defs

set_option autoImplicit false

namespace ParallelCoffeeChallenge

open ParallelCoffee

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
