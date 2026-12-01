import StarLS.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace StarLS

open scoped BigOperators

theorem sum_off_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    (i : α) (c : ℝ) :
    (∑ j : α, if i = j then 0 else c) = ((Fintype.card α : ℝ)-1)*c := by
  have h : ∀ j : α, (if i = j then (0 : ℝ) else c) =
      c - (if i = j then c else 0) := by
    intro j
    by_cases hij : i = j <;> simp [hij]
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  simp <;> ring

/-- Grouping an actual labelled pair sum by the four membership cells. -/
theorem grouped_pairDot (x y z w : ℕ) (u v : Fin 4 → Fin 4 → ℝ) :
    pairDot (fun i j : Blocks x y z w => u (cell i) (cell j))
      (fun i j : Blocks x y z w => v (cell i) (cell j)) =
    blockDot (masses x y z w) u v := by
  classical
  simp only [pairDot, Blocks, Fintype.sum_sum_type, cell, Sum.inl.injEq,
    Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, if_false]
  simp only [sum_off_diagonal, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num [blockDot, masses, Fin.sum_univ_succ]
  ring

/-- Each residual row sums to zero after the pendant parameters have been fitted. -/
theorem residualA_rows (x y z w : ℝ) (hn : 2 < x+y+z+w) (i : Fin 4) :
    (∑ j, masses x y z w j * residualA x y z w i j) -
      residualA x y z w i i = 0 := by
  have h1 : x+y+z+w-1 ≠ 0 := by linarith
  have h2 : x+y+z+w-2 ≠ 0 := by linarith
  fin_cases i <;>
    norm_num [masses, residualA, aPendant, blockCut, sideA, Fin.sum_univ_succ] <;>
    field_simp [h1, h2] <;> ring

theorem residualB_rows (x y z w : ℝ) (hn : 2 < x+y+z+w) (i : Fin 4) :
    (∑ j, masses x y z w j * residualB x y z w i j) -
      residualB x y z w i i = 0 := by
  have h1 : x+y+z+w-1 ≠ 0 := by linarith
  have h2 : x+y+z+w-2 ≠ 0 := by linarith
  fin_cases i <;>
    norm_num [masses, residualB, bPendant, blockCut, sideB, Fin.sum_univ_succ] <;>
    field_simp [h1, h2] <;> ring

/-- The explicit residualized split Gram formula, for arbitrary cell sizes. -/
theorem split_gram_formula (x y z w : ℝ) (hn : 2 < x+y+z+w) :
    blockDot (masses x y z w) (residualA x y z w) (residualB x y z w) =
      crossingGram x y z w := by
  have h1 : x+y+z+w-1 ≠ 0 := by linarith
  have h2 : x+y+z+w-2 ≠ 0 := by linarith
  norm_num [blockDot, masses, residualA, residualB, aPendant, bPendant,
    blockCut, sideA, sideB, crossingGram, crossingNumerator, Fin.sum_univ_succ]
  field_simp [h1, h2]
  ring

theorem labelled_split_gram (x y z w : ℕ) (hn : 2 < (x+y+z+w : ℕ)) :
    pairDot
      (fun i j : Blocks x y z w => residualA x y z w (cell i) (cell j))
      (fun i j : Blocks x y z w => residualB x y z w (cell i) (cell j)) =
      crossingGram x y z w := by
  rw [grouped_pairDot]
  apply split_gram_formula
  exact_mod_cast hn

/-- The same Gram entry is the score of the unresidualized candidate cut metric. -/
theorem split_score_formula (x y z w : ℝ) (hn : 2 < x+y+z+w) :
    blockDot (masses x y z w) (residualA x y z w) (blockCut sideB) =
      crossingGram x y z w := by
  have h1 : x+y+z+w-1 ≠ 0 := by linarith
  have h2 : x+y+z+w-2 ≠ 0 := by linarith
  norm_num [blockDot, masses, residualA, aPendant, blockCut, sideA, sideB,
    crossingGram, crossingNumerator, Fin.sum_univ_succ]
  field_simp [h1, h2]
  ring

theorem labelled_split_score (x y z w : ℕ) (hn : 2 < (x+y+z+w : ℕ)) :
    pairDot
      (fun i j : Blocks x y z w => residualA x y z w (cell i) (cell j))
      (fun i j : Blocks x y z w => blockCut sideB (cell i) (cell j)) =
      crossingGram x y z w := by
  rw [grouped_pairDot]
  apply split_score_formula
  exact_mod_cast hn

/-- No positive cross-score for crossing splits on at most seven taxa. -/
theorem crossing_nonpositive_small (x y z w : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w)
    (hn : x+y+z+w ≤ 7) : crossingGram x y z w ≤ 0 := by
  have hx4 : x ≤ 4 := by omega
  have hy4 : y ≤ 4 := by omega
  have hz4 : z ≤ 4 := by omega
  have hw4 : w ≤ 4 := by omega
  interval_cases x <;> interval_cases y <;> interval_cases z <;> interval_cases w <;>
    norm_num [crossingGram, crossingNumerator] at *

theorem eight_taxon_gram : crossingGram 1 3 3 1 = 6/7 := by
  norm_num [crossingGram, crossingNumerator]

/-- A positive crossing score at every order n = m+5, m at least three. -/
theorem crossing_family_formula (m : ℝ) :
    crossingGram 1 3 m 1 = 12*m*(m-2)/((m+4)*(m+3)) := by
  unfold crossingGram crossingNumerator
  congr 1 <;> ring

theorem crossing_positive_all_orders (m : ℕ) (hm : 3 ≤ m) :
    0 < crossingGram 1 3 m 1 := by
  rw [crossing_family_formula]
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm2 : (0 : ℝ) < (m : ℝ)-2 := by linarith
  apply div_pos
  · exact mul_pos (mul_pos (by norm_num) hm0) hm2
  · positivity

/-- Exact three-regime classifier; the denominator is positive for crossing splits. -/
theorem crossing_positive_iff (x y z w : ℝ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w) :
    0 < crossingGram x y z w ↔
      x*w*(x+w-1) + y*z*(y+z-1) < (x*w-y*z)^2 := by
  have hd : 0 < (x+y+z+w-1)*(x+y+z+w-2) := by
    apply mul_pos <;> linarith
  rw [crossingGram, div_pos_iff_of_pos_right hd]
  unfold crossingNumerator
  constructor <;> intro h <;> linarith

theorem crossing_zero_iff (x y z w : ℝ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w) :
    crossingGram x y z w = 0 ↔
      (x*w-y*z)^2 = x*w*(x+w-1) + y*z*(y+z-1) := by
  have hd : 0 < (x+y+z+w-1)*(x+y+z+w-2) := by
    apply mul_pos <;> linarith
  rw [crossingGram, div_eq_zero_iff]
  constructor
  · intro h
    rcases h with h | h
    · unfold crossingNumerator at h
      linarith
    · exact False.elim ((ne_of_gt hd) h)
  · intro h
    left
    unfold crossingNumerator
    linarith

theorem crossing_negative_iff (x y z w : ℝ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w) :
    crossingGram x y z w < 0 ↔
      (x*w-y*z)^2 < x*w*(x+w-1) + y*z*(y+z-1) := by
  have hd : 0 < (x+y+z+w-1)*(x+y+z+w-2) := by
    apply mul_pos <;> linarith
  rw [crossingGram, div_lt_iff₀ hd]
  simp only [zero_mul]
  unfold crossingNumerator
  constructor <;> intro h <;> linarith

end StarLS
