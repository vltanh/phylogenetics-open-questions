import LocalBioNJ.Defs

set_option autoImplicit false

open scoped BigOperators

namespace LocalBioNJChallenge

open LocalBioNJ

theorem split_score {n : ℕ} (S : Finset (Fin n)) (w : ℝ) (a b : Fin n) (hab : a ≠ b) :
    -(q (cutDistance S w) Finset.univ a b) / 2 = w * oppositeReward S a b :=
  sorry

theorem reciprocal_basin {n : ℕ} (Q : Matrix n) (rank : Fin n → Fin n → ℕ)
    (edges : Fin n → Fin n → Prop) (next : Fin n → Fin n)
    (symmetric : ∀ a b, Q a b = Q b a ∧ (edges a b ↔ edges b a))
    (order : CommonOrder rank) (rule : RowNext Q rank edges next)
    (a : Fin n) (eligible : ∃ b, b ≠ a ∧ edges a b) :
    ∃ i j, i ≠ j ∧ ReachesPair next a i j :=
  sorry

theorem true_cherry_row {n : ℕ} (hn : 4 ≤ n) (T : WeightedSplits n)
    (tree : PositiveBinary T) (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (real : CherryIn T Finset.univ a b) :
    q T.distance Finset.univ a b < q T.distance Finset.univ a c :=
  sorry

theorem sharp_upper_bound {n : ℕ} (hn : 4 ≤ n) (T : WeightedSplits n)
    (tree : PositiveBinary T) (rank : Fin n → Fin n → ℕ) (order : CommonOrder rank)
    (next : Fin n → Fin n)
    (rule : RowNext (q T.distance Finset.univ) rank (fun _ _ => True) next) :
    (BadStarts T next).card ≤ n - 4 ∧ (n ≤ 5 → (BadStarts T next).card = 0) :=
  sorry

theorem high_false_basin (n : ℕ) (hn : 6 ≤ n) :
    ∃ (T : WeightedSplits n) (rank : Fin n → Fin n → ℕ) (next : Fin n → Fin n)
      (i j : Fin n), PositiveBinary T ∧ CommonOrder rank ∧
      RowNext (q T.distance Finset.univ) rank (fun _ _ => True) next ∧
      i ≠ j ∧ ¬ CherryIn T Finset.univ i j ∧
      (BadStarts T next).card = n - 4 ∧
      ∃ B : Finset (Fin n), B.card = n - 4 ∧ ∀ a ∈ B, ReachesPair next a i j :=
  sorry

theorem quartet_guard_exact {n : ℕ} (T : WeightedSplits n) (tree : PositiveBinary T)
    (D : Matrix n) (delta : ℝ) (noisy : DistanceError D T.distance delta)
    (large : ∀ S ∈ T.splits, 2 * delta < T.length S)
    (R : Finset (Fin n)) (many : 4 ≤ R.card) (a b : Fin n)
    (aR : a ∈ R) (bR : b ∈ R) (ab : a ≠ b) :
    Guarded D R 0 a b ↔ CherryIn T R a b :=
  sorry

theorem quartet_guard_certificate {n : ℕ} (T : WeightedSplits n) (tree : PositiveBinary T)
    (D : Matrix n) (delta : ℝ) (noisy : DistanceError D T.distance delta)
    (R : Finset (Fin n)) (many : 4 ≤ R.card) (a b : Fin n)
    (aR : a ∈ R) (bR : b ∈ R) (ab : a ≠ b)
    (cert : Guarded D R (4 * delta) a b) : CherryIn T R a b :=
  sorry

theorem bioWeight_minimizes {n : ℕ} (V : Matrix n) (R : Finset (Fin n))
    (many : 3 ≤ R.card) (i j : Fin n) (iR : i ∈ R) (jR : j ∈ R) (ij : i ≠ j)
    (lambda : ℝ) (valid : 0 ≤ lambda ∧ lambda ≤ 1) :
    (∑ k ∈ (R.erase i).erase j, varianceReduction V i j k (bioWeight V R i j)) ≤
      ∑ k ∈ (R.erase i).erase j, varianceReduction V i j k lambda :=
  sorry

end LocalBioNJChallenge
