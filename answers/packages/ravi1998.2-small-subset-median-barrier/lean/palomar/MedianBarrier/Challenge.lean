import MedianBarrier.Defs

namespace MedianBarrierChallenge

open MedianBarrier
open Finset
open scoped BigOperators

theorem scoring_is_metric {n p : ℕ} (M : ℕ) (hM : 3 ≤ M) :
    IsMetricScoring (@symbolDistance n p M) := by
  sorry

theorem scoring_range {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (x y : Option (Letter n p)) (hxy : x ≠ y) :
    M - 1 ≤ symbolDistance M x y ∧ symbolDistance M x y ≤ 3 * M := by
  sorry

theorem edit_to_is_column_minimum {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (w : List α) (y : α) :
    (∀ a : List (Column α), leftWord a = w → rightWord a = [y] →
      editTo d g w y ≤ alignmentCost d g a) ∧
    (∃ a : List (Column α), leftWord a = w ∧ rightWord a = [y] ∧
      alignmentCost d g a = editTo d g w y) := by
  sorry

theorem nonsingleton_edit_lower {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (w : List α) (y : α) (h : w.length ≠ 1) : g ≤ editTo d g w y := by
  sorry

theorem every_subset_median_is_singleton {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (A : Finset (Fin n)) (hA : A.Nonempty) (w : List (Letter n p))
    (hw : IsMedian M A w) : w.length = 1 := by
  sorry

theorem hub_is_no_small_subset_median {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (hn : p ≤ n) (A : Finset (Fin n)) (hA : A.Nonempty) (hp : A.card ≤ p) :
    ¬ IsMedian M A ([.hub] : List (Letter n p)) := by
  sorry

theorem candidate_characterization {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (hp : 2 ≤ p) (hn : p ≤ n) (w : List (Letter n p)) :
    IsCandidate M w ↔ ∃ x : Letter n p, x ≠ .hub ∧ w = [x] := by
  sorry

theorem star_leaf_cost {n p : ℕ} (M : ℕ) (j : Fin n) :
    starCost M ([.leaf j] : List (Letter n p)) = leafCost n M := by
  sorry

theorem star_decoy_cost {n p : ℕ} (M : ℕ) (S : Block n p) :
    starCost M [.decoy S] = decoyCost n p M := by
  sorry

theorem hub_is_unique_global_optimum {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (hp : 2 ≤ p) (hn : 2 * p + 2 ≤ n) (w : List (Letter n p)) :
    n * M ≤ starCost M w ∧ (starCost M w = n * M ↔ w = [.hub]) := by
  sorry

theorem exact_pool_optimum {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (hp : 2 ≤ p) (hn : p ≤ n) :
    (∀ w : List (Letter n p), IsCandidate M w → poolCost n p M ≤ starCost M w) ∧
    (∃ w : List (Letter n p), IsCandidate M w ∧ starCost M w = poolCost n p M) := by
  sorry

theorem triple_star_obstruction (n : ℕ) (hn : 8 ≤ n) :
    starCost n ([.hub] : List (Letter n 3)) = n ^ 2 ∧
    (∀ w : List (Letter n 3), n ^ 2 ≤ starCost n w ∧
      (starCost n w = n ^ 2 ↔ w = [.hub])) ∧
    (∀ w : List (Letter n 3), IsCandidate n w →
      2 * (n - 1) ^ 2 ≤ starCost n w) ∧
    (∃ w : List (Letter n 3), IsCandidate n w ∧ starCost n w = 2 * (n - 1) ^ 2) := by
  sorry

theorem no_factor_below_two (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q)
    (w : List (Letter (witnessSize p q) p))
    (hw : IsCandidate (witnessSize p q) w) :
    (2 * (q : ℤ) - 1) * (witnessSize p q : ℤ) ^ 2 <
      (q : ℤ) * (starCost (witnessSize p q) w : ℤ) := by
  sorry

theorem star_medoid_upper {α : Type*} {n : ℕ} (d : α → α → ℕ)
    (hd : IsMetricScoring d) (leaves : Fin n → α) (center : α) (hn : 0 < n) :
    ∃ j : Fin n, n * metricStarCost d leaves (leaves j) ≤
      2 * (n - 1) * metricStarCost d leaves center := by
  sorry

end MedianBarrierChallenge
