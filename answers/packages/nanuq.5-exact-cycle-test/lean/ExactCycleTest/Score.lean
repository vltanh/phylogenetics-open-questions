module

public import ExactCycleTest.Search
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

theorem branch_formula (n : ℕ) (y : Counts) (i : Axis) (x : ℝ)
    (hy : (∑ j, y j) = n) :
    likelihood (branch i x) y = x ^ y i * ((1-x)/2)^(n-y i) := by
  rw [Fin.sum_univ_three] at hy
  rw [likelihood, Fin.prod_univ_three]
  fin_cases i <;> norm_num [branch]
  · rw [show n-y 0 = y 1+y 2 by omega, pow_add]; ring
  · rw [show n-y 1 = y 0+y 2 by omega, pow_add]; ring
  · rw [show n-y 2 = y 0+y 1 by omega, pow_add]; ring

theorem ratio_score_range (a : ℝ) (n : ℕ) (y : Counts)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hy : (∑ j, y j) = n) :
    0 < ratio a n y ∧ ratio a n y ≤ 1 := by
  refine ⟨ratio_positive a n y ha ha' hn hy, ?_⟩
  obtain ⟨p, ⟨i,x,hx,hx',rfl⟩, he⟩ := (ratio_lrt a n y ha ha' hn hy).1
  have hp := branch_simplex i (ha.trans hx) hx'
  rw [he, div_le_one (empirical_pos n y hn)]
  exact saturated_max n y hn hy _ hp.1 hp.2.le

theorem ratio_accept (a s : ℝ) (n : ℕ) (y : Counts) (hn : 0 < n) :
    s < ratio a n y ↔ ∃ i, s < branchRatio a n i y := by
  have hp := empirical_pos n y hn
  simp only [ratio, branchRatio, lt_div_iff₀ hp, lt_max_iff]
  constructor
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨i,h⟩
    fin_cases i
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end ExactCycleTest
