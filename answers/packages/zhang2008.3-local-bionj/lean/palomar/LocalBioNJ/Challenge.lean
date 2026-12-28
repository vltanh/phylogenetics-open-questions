import LocalBioNJ.Defs

set_option autoImplicit false

open scoped BigOperators

namespace LocalBioNJ

theorem split_score {n : ℕ} (S : Finset (Fin n)) (w : ℝ) (a b : Fin n) (_hab : a ≠ b) :
    -(q (cutDistance S w) Finset.univ a b) / 2 = w * oppositeReward S a b := by
  sorry

theorem reciprocal_basin {n : ℕ} (Q : Matrix n) (rank : Fin n → Fin n → ℕ)
    (edges : Fin n → Fin n → Prop) (next : Fin n → Fin n)
    (symmetric : ∀ a b, Q a b = Q b a ∧ (edges a b ↔ edges b a))
    (order : CommonOrder rank) (rule : RowNext Q rank edges next)
    (a : Fin n) (eligible : ∃ b, b ≠ a ∧ edges a b) :
    ∃ i j, i ≠ j ∧ ReachesPair next a i j := by
  sorry

theorem bioWeight_minimizes {n : ℕ} (V : Matrix n) (R : Finset (Fin n))
    (_many : 3 ≤ R.card) (i j : Fin n) (iR : i ∈ R) (jR : j ∈ R) (ij : i ≠ j)
    (lambda : ℝ) (valid : 0 ≤ lambda ∧ lambda ≤ 1) :
    (∑ k ∈ (R.erase i).erase j, varianceReduction V i j k (bioWeight V R i j)) ≤
      ∑ k ∈ (R.erase i).erase j, varianceReduction V i j k lambda := by
  sorry

theorem true_cherry_row_of_cut {n : ℕ} (T : WeightedSplits n)
    (tree : PositiveBinary T) (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c)
    (cherry : CherryIn T Finset.univ a b)
    (witness : ∃ S ∈ T.splits, ¬ (b ∈ S ↔ c ∈ S)) :
    q T.distance Finset.univ a b < q T.distance Finset.univ a c := by
  sorry

theorem protected_starts_bound {n : ℕ} (T : WeightedSplits n) (next : Fin n → Fin n)
    (P : Finset (Fin n)) (knownPairs : ∀ a ∈ P,
      next (next a) = a ∧ CherryIn T Finset.univ a (next a)) :
    (BadStarts T next).card ≤ n - P.card ∧
      (n ≤ P.card + 1 → (BadStarts T next).card = 0) := by
  sorry

theorem quartet_guard_certificate {n : ℕ} (T : WeightedSplits n) (tree : PositiveBinary T)
    (D : Matrix n) (delta : ℝ) (noisy : DistanceError D T.distance delta)
    (R : Finset (Fin n)) (_many : 4 ≤ R.card) (a b : Fin n)
    (_aR : a ∈ R) (_bR : b ∈ R) (ab : a ≠ b)
    (cert : Guarded D R (4 * delta) a b) : CherryIn T R a b := by
  sorry

theorem quartet_guard_exact_sound {n : ℕ} (T : WeightedSplits n) (tree : PositiveBinary T)
    (D : Matrix n) (delta : ℝ) (noisy : DistanceError D T.distance delta)
    (large : ∀ S ∈ T.splits, 2 * delta < T.length S)
    (R : Finset (Fin n)) (a b : Fin n) (ab : a ≠ b) : Guarded D R 0 a b → CherryIn T R a b := by
  sorry

theorem quartet_guard_of_resolved {n : ℕ} (T : WeightedSplits n) (tree : PositiveBinary T)
    (resolved : ResolvedQuartets T) (D : Matrix n) (delta : ℝ) (noisy : DistanceError D T.distance delta)
    (large : ∀ S ∈ T.splits, 2 * delta < T.length S)
    (R : Finset (Fin n)) (a b : Fin n) (aR : a ∈ R) (bR : b ∈ R) (ab : a ≠ b) :
    Guarded D R 0 a b ↔ CherryIn T R a b := by
  sorry

theorem six_leaf_false_basin (rank : Fin 6 → Fin 6 → ℕ) :
    PositiveBinary sixTree ∧
    RowNext (q sixTree.distance Finset.univ) rank (fun _ _ => True) sixRow ∧
    ReachesPair sixRow 2 2 3 ∧ ReachesPair sixRow 3 2 3 ∧
    ¬ CherryIn sixTree Finset.univ 2 3 ∧
    BadStarts sixTree sixRow = ({2, 3} : Finset (Fin 6)) := by
  sorry

end LocalBioNJ
