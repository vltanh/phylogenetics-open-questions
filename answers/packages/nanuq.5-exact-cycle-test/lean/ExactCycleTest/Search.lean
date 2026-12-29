module

public import ExactCycleTest.Projection
public import ExactCycleTest.Statistic
public import ExactCycleTest.Tail
public import ExactCycleTest.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

theorem ratio_lrt (a : ℝ) (n : ℕ) (y : Counts)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hy : (∑ i, y i) = n) :
    (∃ p, cycleNull a p ∧ ratio a n y = likelihood p y / likelihood (empirical n y) y) ∧
      ∀ p, cycleNull a p → likelihood p y / likelihood (empirical n y) y ≤ ratio a n y := by
  constructor
  · have he : ∃ i, max (branchMLE a n y 0)
        (max (branchMLE a n y 1) (branchMLE a n y 2)) = branchMLE a n y i := by
      rcases le_total (branchMLE a n y 0)
        (max (branchMLE a n y 1) (branchMLE a n y 2)) with h|h
      · rw [max_eq_right h]
        rcases le_total (branchMLE a n y 1) (branchMLE a n y 2) with h'|h'
        · exact ⟨2, max_eq_right h'⟩
        · exact ⟨1, max_eq_left h'⟩
      · exact ⟨0, max_eq_left h⟩
    obtain ⟨i, hi⟩ := he
    let x := max a (empirical n y i)
    have hx := max_le ha'.le (simplex_hi (empirical_simplex _ _ hn hy) i)
    refine ⟨branch i x, ⟨i,x, le_max_left _ _, hx, rfl⟩, ?_⟩
    unfold ratio
    rw [hi]
    rfl
  · rintro p ⟨i,z,hz,hz',rfl⟩
    exact div_le_div_of_nonneg_right ((branch_maximum a n y i ha ha' hn hy z hz hz').trans
      (upper_three (branchMLE a n y) i)) (empirical_pos n y hn).le

theorem ratio_positive (a : ℝ) (n : ℕ) (y : Counts) (ha : 0 ≤ a)
    (ha' : a < 1) (hn : 0 < n) (hy : (∑ i, y i) = n) :
    0 < ratio a n y := by
  exact div_pos (lt_max_of_lt_left (branch_positive a n y 0 ha ha' hn hy))
    (empirical_pos n y hn)

theorem branch_duality (a : ℝ) (n : ℕ) (y : Counts) (i : Axis)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hy : (∑ j, y j) = n) :
    ∃ r : CF, (∀ j, 0 ≤ r j) ∧ branchRatio a n i y * likelihood r y = 1 ∧
      ∀ z : Counts, (∑ j, z j) = n → branchRatio a n i z * likelihood r z ≤ 1 := by
  obtain ⟨r, hr, ht, he⟩ := dual_witness a n y i ha ha' hn hy
  refine ⟨r, hr, ?_, ?_⟩
  · rw [branchRatio, div_mul_eq_mul_div, he, div_self (empirical_pos n y hn).ne']
  · intro z hz
    let x := max a (empirical n z i)
    have hl : a ≤ x := le_max_left _ _
    have hu : x ≤ 1 := max_le ha'.le (simplex_hi (empirical_simplex n z hn hz) i)
    rw [branchRatio, div_mul_eq_mul_div, div_le_one (empirical_pos n z hn)]
    change likelihood (branch i x) z * _ ≤ _
    rw [← lik_mul]
    exact saturated_max _ _ hn hz _
      (fun j => mul_nonneg ((branch_simplex i (ha.trans hl) hu).1 j) (hr j)) (ht x hl hu)

lemma row_total (n m j : ℕ) (h : m+j ≤ n) :
    (∑ i, row n m j i) = n := obs_total ((mem_grid (n := n) (c := ⟨m,j⟩)).mpr h)

lemma midpoint_identity (n m j : ℕ) (r : CF) (h : j+2 ≤ n-m) :
    likelihood r (row n m (j+1)) ^ 2 =
      likelihood r (row n m j) * likelihood r (row n m (j+2)) := by
  unfold likelihood
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul, ← pow_add]
  congr 1
  fin_cases i <;> norm_num [row] <;> omega

theorem row_concavity (a : ℝ) (n m j : ℕ) (i : Axis)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hj : j+2 ≤ n-m) :
    branchRatio a n i (row n m j) * branchRatio a n i (row n m (j+2)) ≤
      branchRatio a n i (row n m (j+1)) ^ 2 := by
  let y := row n m (j+1)
  let u := row n m j
  let v := row n m (j+2)
  obtain ⟨r, hnneg, he, hr⟩ := branch_duality a n y i ha ha' hn (row_total _ _ _ (by omega))
  have hm : 0 < branchRatio a n i y := div_pos (branch_positive a n y i ha ha' hn
    (row_total _ _ _ (by omega))) (empirical_pos n y hn)
  have hl : 0 < likelihood r y := pos_of_mul_pos_right (he.symm ▸ zero_lt_one) hm.le
  have hb : 0 < branchRatio a n i u := div_pos (branch_positive a n u i ha ha' hn
    (row_total _ _ _ (by omega))) (empirical_pos n u hn)
  have hu := hr u (row_total _ _ _ (by omega))
  have hv := hr v (row_total _ _ _ (by omega))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  rw [← mul_pow, he, one_pow, midpoint_identity n m j r hj, mul_mul_mul_comm]
  exact (mul_le_of_le_one_right (mul_nonneg hb.le (lik_nonneg r u hnneg)) hv).trans hu

theorem row_ratio_positive (a : ℝ) (n m j : ℕ) (i : Axis)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hm : m ≤ n) (hj : j ≤ n-m) :
    0 < branchRatio a n i (row n m j) := by
  exact div_pos (branch_positive _ _ _ _ ha ha' hn (row_total _ _ _ (by omega)))
    (empirical_pos n _ hn)

theorem profile_slopes (a : ℝ) (n m : ℕ) (i : Axis)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hm : m ≤ n) :
    ∀ j k, j ≤ k → k < n-m →
      profile a n m i (j+1) - profile a n m i j ≤
      profile a n m i (k+1) - profile a n m i k := by
  intro j k hjk
  induction k, hjk using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ k hk ih =>
    intro h
    refine le_trans (ih (by omega)) ?_
    have h₀ := row_ratio_positive a n m k i ha ha' hn hm (by omega)
    have h₂ := row_ratio_positive a n m (k+2) i ha ha' hn hm (by omega)
    have hb := Real.log_le_log (mul_pos h₀ h₂) (row_concavity a n m k i ha ha' hn h)
    rw [Real.log_mul h₀.ne' h₂.ne', Real.log_pow] at hb
    unfold profile
    norm_num at hb
    linarith

theorem strict_row_interval (a s : ℝ) (n m u v w : ℕ) (i : Axis)
    (ha : 0 ≤ a) (ha' : a < 1) (hs : 0 < s) (hn : 0 < n) (hm : m ≤ n)
    (hu : u ≤ v) (hv : v ≤ w) (hw : w ≤ n-m)
    (hl : s < branchRatio a n i (row n m u)) (hr : s < branchRatio a n i (row n m w)) :
    s < branchRatio a n i (row n m v) := by
  have ht := sublevel_no_gap (profile a n m i) (n-m) u v w (-Real.log s)
    (profile_slopes a n m i ha ha' hn hm) hu hv hw
    (neg_lt_neg (Real.log_lt_log hs hl)) (neg_lt_neg (Real.log_lt_log hs hr))
  exact (Real.log_lt_log_iff hs
    (row_ratio_positive a n m v i ha ha' hn hm (hv.trans hw))).mp (neg_lt_neg_iff.mp ht)

end ExactCycleTest
