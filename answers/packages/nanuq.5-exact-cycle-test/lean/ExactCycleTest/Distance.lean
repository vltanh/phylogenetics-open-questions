module

public import ExactCycleTest.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

lemma sum_axis (p : CF) (i j k : Axis) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ l, p l) = p i + p j + p k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at * <;> ring

lemma absolute_sum (a b : ℝ) : |a|+|b| = max |a+b| |a-b| := by
  rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg]
  repeat' first | rw [max_def]
  split_ifs <;> linarith

theorem branch_loss (x : ℝ) (p : CF) (i j k : Axis)
    (hp : simplex p) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    lossL1 p (branch i x) = |p i - x| + max |p i - x| |p j - p k| := by
  have hsum := (sum_axis p i j k hij hik hjk).symm.trans hp.2
  unfold lossL1
  rw [sum_axis _ i j k hij hik hjk]
  simp only [branch, ↓reduceIte, hij, hik]
  rw [add_assoc, absolute_sum, show p j - (1-x)/2 + (p k - (1-x)/2) = -(p i-x) by linarith,
    abs_neg, show p j - (1-x)/2 - (p k - (1-x)/2) = p j - p k by ring]

lemma abs_clamp (p a : ℝ) : |p - max a p| = max 0 (a-p) := by
  rcases le_total a p with h|h
  · rw [max_eq_right h, sub_self, abs_zero, max_eq_left (sub_nonpos.mpr h)]
  · rw [max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
    ring

set_option linter.unusedVariables false in
theorem branch_clamp_formula (a : ℝ) (p : CF) (i j k : Axis)
    (hp : simplex p) (ha : 0 ≤ a ∧ a ≤ 1)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let delta := max 0 (a - p i)
    distanceToBranch a i p = delta + max delta |p j - p k| := by
  unfold distanceToBranch
  rw [branch_loss _ _ _ j k hp hij hik hjk, abs_clamp]

theorem branch_clamp_minimum (a x : ℝ) (p : CF) (i : Axis)
    (hp : simplex p) (ha : 0 ≤ a) (hax : a ≤ x) (hx : x ≤ 1) :
    distanceToBranch a i p ≤ lossL1 p (branch i x) := by
  have choose : ∃ j k : Axis, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    fin_cases i
    · exact ⟨1,2, by decide⟩
    · exact ⟨0,2, by decide⟩
    · exact ⟨0,1, by decide⟩
  obtain ⟨j,k,hij,hik,hjk⟩ := choose
  rw [branch_clamp_formula a p i j k hp ⟨ha, hax.trans hx⟩ hij hik hjk,
    branch_loss _ _ _ j k hp hij hik hjk]
  have h : max 0 (a - p i) ≤ |p i - x| :=
    max_le (abs_nonneg _) (by linarith [neg_le_abs (p i - x)])
  exact add_le_add h (max_le_max h le_rfl)

theorem nearest_axis (a : ℝ) (p : CF) :
    ∃ i, distance a p = distanceToBranch a i p := by
  unfold distance
  by_cases h : distanceToBranch a 0 p ≤ min (distanceToBranch a 1 p) (distanceToBranch a 2 p)
  · exact ⟨0, min_eq_left h⟩
  rw [min_eq_right (le_of_not_ge h)]
  rcases le_total (distanceToBranch a 1 p) (distanceToBranch a 2 p) with h|h
  · exact ⟨1, min_eq_left h⟩
  · exact ⟨2, min_eq_right h⟩

theorem distance_minimizer (a : ℝ) (p : CF) (hp : simplex p) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∃ q, cycleNull a q ∧ distance a p = lossL1 p q) ∧
      ∀ q, cycleNull a q → distance a p ≤ lossL1 p q := by
  constructor
  · obtain ⟨i,h⟩ := nearest_axis a p
    exact ⟨branch i (max a (p i)), ⟨i, _, le_max_left _ _,
      max_le ha' (simplex_hi hp i), rfl⟩, h⟩
  · rintro q ⟨i,x,hx,hx',rfl⟩
    refine le_trans ?_ (branch_clamp_minimum a x p i hp ha hx hx')
    unfold distance
    fin_cases i
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)

theorem loss_triangle (p q r : CF) : lossL1 p r ≤ lossL1 p q + lossL1 q r := by
  unfold lossL1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _

theorem distance_lower (a : ℝ) (p q : CF) (hp : simplex p) (hq : simplex q)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    distance a p - lossL1 p q ≤ distance a q := by
  obtain ⟨r, hr, he⟩ := (distance_minimizer a q hq ha ha').1
  linarith [loss_triangle p q r, (distance_minimizer a p hp ha ha').2 r hr]

end ExactCycleTest
