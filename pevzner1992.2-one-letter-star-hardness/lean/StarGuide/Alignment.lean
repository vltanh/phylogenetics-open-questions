import StarGuide.Metric
import StarGuide.Counting

namespace StarGuide

open Finset
open scoped BigOperators

theorem words_have_length_one {t r : ℕ} (x : Node t r) : (singleWord x).length = 1 := rfl

/- This is the graph-to-alignment bridge: the closed pair formula is proved
   equal to the sum of the actual symbol costs in the alignment's columns. -/
theorem pairScore_is_column_sum {t r : ℕ} (D : ℤ) (G : Graph t r)
    (a : Alignment t r) (x y : Node t r) :
    pairScore D G a x y = columnPairScore D G a x y := by
  by_cases hcol : a.column x = a.column y
  · have hpoint (j : Fin a.width) :
        symbolDistance D G (cell a x j) (cell a y j) =
          if a.column x = j then letterDistance D G x y else 0 := by
      by_cases hx : a.column x = j
      · have hy : a.column y = j := hcol.symm.trans hx
        simp [cell, hx, hy, symbolDistance]
      · have hy : a.column y ≠ j := fun h => hx (hcol.trans h)
        simp [cell, hx, hy, symbolDistance]
    simp only [pairScore, if_pos hcol, columnPairScore]
    simp_rw [hpoint]
    simp
  · have hpoint (j : Fin a.width) :
        symbolDistance D G (cell a x j) (cell a y j) =
          (if a.column x = j then D else 0) + (if a.column y = j then D else 0) := by
      by_cases hx : a.column x = j
      · have hy : a.column y ≠ j := fun h => hcol (hx.trans h.symm)
        simp [cell, hx, hy, symbolDistance]
      · by_cases hy : a.column y = j
        · simp [cell, hx, hy, symbolDistance]
        · simp [cell, hx, hy, symbolDistance]
    simp only [pairScore, if_neg hcol, columnPairScore]
    simp_rw [hpoint, sum_add_distrib]
    simp <;> ring

lemma pairScore_lower {t r : ℕ} {D : ℤ} (G : Graph t r) (hD : 2 ≤ D)
    (a : Alignment t r) (x y : Node t r) :
    letterDistance D G x y ≤ pairScore D G a x y := by
  unfold pairScore
  split_ifs
  · exact le_rfl
  · exact letter_le_twice G hD x y

lemma guideScore_mono {t r : ℕ} (p : Guide t r) {u v : Node t r → Node t r → ℤ}
    (hλ : 0 ≤ communicationWeight t r) (h : ∀ x y, u x y ≤ v x y) :
    guideScore p u ≤ guideScore p v := by
  have hs : spokeSum p u ≤ spokeSum p v :=
    sum_le_sum (fun x _ => h (p none) (p (some x)))
  have hi : withinSum p u ≤ withinSum p v := by
    apply sum_le_sum
    intro b _
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    split_ifs
    · exact le_rfl
    · exact h _ _
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * communicationWeight t r by linarith)
  unfold guideScore
  linarith

theorem canonical_is_minimum {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (p : Guide t r) (a : Alignment t r) :
    canonicalScore D G p ≤ alignmentScore D G p a := by
  exact guideScore_mono p (parameter_bounds ht hr).2.1 (pairScore_lower G (by omega) a)

theorem one_column_attains {t r : ℕ} (D : ℤ) (G : Graph t r) (p : Guide t r) :
    alignmentScore D G p (oneColumn t r) = canonicalScore D G p := by
  simp only [alignmentScore, pairScore, oneColumn, ↓reduceIte, canonicalScore]

end StarGuide
