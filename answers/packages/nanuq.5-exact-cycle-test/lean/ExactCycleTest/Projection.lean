module

public import ExactCycleTest.Saturated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

lemma slope_bound (a t z : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : a < 1)
    (hz : 0 ≤ z) (haz : a ≤ z) (hz' : z ≤ 1) :
    z*(t/max a t) + (1-z)*((1-t)/(1-max a t)) ≤ 1 := by
  rcases le_or_gt a t with h|h
  · rw [max_eq_right h]
    rcases ht.eq_or_lt with h₀|h₀
    · rw [← h₀]; simp [hz]
    rcases ht'.eq_or_lt with h₁|h₁
    · rw [h₁]; simpa using hz'
    rw [div_self h₀.ne', div_self (sub_pos.mpr h₁).ne']
    linarith
  · rw [max_eq_left h.le]
    have h₀ := ht.trans_lt h
    have h₁ := sub_pos.mpr ha
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr haz)]

lemma sum_branch_product (i : Axis) (p : CF) (x z : ℝ) (hp : simplex p) :
    (∑ j, branch i z j * (p j / branch i x j)) =
      z*(p i/x) + (1-z)*((1-p i)/(1-x)) := by
  have hs := hp.2
  rw [Fin.sum_univ_three] at hs ⊢
  fin_cases i <;> norm_num [branch, div_div_eq_mul_div]
  · rw [show 1-p 0 = p 1+p 2 by linarith]
    ring
  · rw [show 1-p 1 = p 0+p 2 by linarith]
    ring
  · rw [show 1-p 2 = p 0+p 1 by linarith]
    ring

theorem dual_witness (a : ℝ) (n : ℕ) (y : Counts) (i : Axis) (ha : 0 ≤ a)
    (ha' : a < 1) (hn : 0 < n) (hy : (∑ j, y j) = n) :
    ∃ r : CF, (∀ j, 0 ≤ r j) ∧
      (∀ z, a ≤ z → z ≤ 1 → (∑ j, branch i z j * r j) ≤ 1) ∧
      branchMLE a n y i * likelihood r y = likelihood (empirical n y) y := by
  let p := empirical n y
  let x := max a (p i)
  let q := branch i x
  have hp := empirical_simplex n y hn hy
  have hx : 0 ≤ x := le_max_of_le_left ha
  have hx' : x ≤ 1 := max_le ha'.le (simplex_hi hp i)
  have hq := branch_simplex i hx hx'
  refine ⟨fun j => p j / q j, fun j => div_nonneg (hp.1 j) (hq.1 j), ?_, ?_⟩
  · intro z hz hz'
    rw [sum_branch_product i p x z hp]
    exact slope_bound a (p i) z (hp.1 _) (simplex_hi hp _) ha' (ha.trans hz) hz hz'
  · change likelihood q y * _ = likelihood p y
    rw [← lik_mul]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : y j = 0
    · simp [hj]
    have hpj : 0 < p j := by unfold p empirical; positivity
    have hqj : 0 < q j := by
      unfold q branch
      split
      · rename_i he
        rw [← he] at hpj
        exact hpj.trans_le (le_max_right _ _)
      · rename_i he
        have hs : p i + p j ≤ 1 := by
          have hm := hp.2
          rw [Fin.sum_univ_three] at hm
          have h₀ : 0 ≤ p 0 := hp.1 _
          have h₁ : 0 ≤ p 1 := hp.1 _
          have h₂ : 0 ≤ p 2 := hp.1 _
          change p 0+p 1+p 2 = 1 at hm
          fin_cases i <;> fin_cases j <;> norm_num at he <;> norm_num <;> linarith
        have ht : x < 1 := max_lt ha' (by linarith)
        linarith
    simp only [mul_div_cancel₀ _ hqj.ne']

theorem branch_maximum (a : ℝ) (n : ℕ) (y : Counts) (i : Axis) (ha : 0 ≤ a)
    (ha' : a < 1) (hn : 0 < n) (hy : (∑ j, y j) = n) (z : ℝ) (hz : a ≤ z) (hz' : z ≤ 1) :
    likelihood (branch i z) y ≤ branchMLE a n y i := by
  obtain ⟨r, hr, h, he⟩ := dual_witness a n y i ha ha' hn hy
  have hp := empirical_pos n y hn
  have ht : 0 < likelihood r y := lt_of_le_of_ne (lik_nonneg r y hr)
    (by intro hh; rw [← hh, mul_zero] at he; linarith)
  apply le_of_mul_le_mul_right _ ht
  rw [← lik_mul, he]
  apply saturated_max n y hn hy _ _ (h z hz hz')
  exact fun j => mul_nonneg ((branch_simplex i (ha.trans hz) hz').1 j) (hr j)

theorem branch_positive (a : ℝ) (n : ℕ) (y : Counts) (i : Axis) (ha : 0 ≤ a)
    (ha' : a < 1) (hn : 0 < n) (hy : (∑ j, y j) = n) :
    0 < branchMLE a n y i := by
  apply lt_of_lt_of_le _ (branch_maximum a n y i ha ha' hn hy ((a+1)/2)
    (by linarith) (by linarith))
  apply Finset.prod_pos
  intro j _
  apply pow_pos
  unfold branch
  split <;> linarith

end ExactCycleTest
