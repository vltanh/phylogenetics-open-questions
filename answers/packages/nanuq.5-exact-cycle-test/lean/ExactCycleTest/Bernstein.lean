module

public import ExactCycleTest.Model
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

theorem binom_total (n : ℕ) (x : ℝ) :
    (∑ m ∈ Finset.range (n+1), binom n x m) = 1 := by
  convert (add_pow x (1-x) n).symm using 1
  · apply Finset.sum_congr rfl
    intro m _
    unfold binom
    ring
  · simp

theorem binom_nonneg (n m : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ binom n x m := by
  have hp := sub_nonneg.mpr hx'
  unfold binom
  positivity

theorem controls_range (a s : ℝ) (n m : ℕ) :
    0 ≤ tailControls a n s m ∧ tailControls a n s m ≤ 1 := by
  have h j := binom_nonneg (n-m) j (1/2) (by norm_num) (by norm_num)
  unfold tailControls
  constructor
  · apply Finset.sum_nonneg
    intro j _
    split
    · exact h j
    · exact le_rfl
  · refine le_trans ?_ (binom_total (n-m) (1/2)).le
    apply Finset.sum_le_sum
    intro j _
    split
    · exact le_rfl
    · exact h j

theorem bernstein_const (n : ℕ) (c x : ℝ) :
    bernstein n (fun _ => c) x = c := by
  unfold bernstein
  rw [← Finset.mul_sum, binom_total, mul_one]

theorem bernstein_mono (n : ℕ) {b c : ℕ → ℝ} {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h : ∀ i, i ≤ n → b i ≤ c i) :
    bernstein n b x ≤ bernstein n c x := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    (binom_nonneg n i _ hx hx')

theorem bernstein_upper (n : ℕ) {b : ℕ → ℝ} {x M : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h : ∀ i, i ≤ n → b i ≤ M) :
    bernstein n b x ≤ M := by
  exact (bernstein_mono n (c := fun _ => M) hx hx' h).trans_eq (bernstein_const n M x)

theorem bernstein_affine (n : ℕ) (b c : ℕ → ℝ) (u v x : ℝ) :
    bernstein n (fun i => u*b i+v*c i) x = u*bernstein n b x + v*bernstein n c x := by
  unfold bernstein
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem bernstein_zero (n : ℕ) (b : ℕ → ℝ) :
    bernstein n b 0 = b 0 := by
  unfold bernstein
  rw [Finset.sum_range_succ']
  simp [binom]

theorem bernstein_one (n : ℕ) (b : ℕ → ℝ) :
    bernstein n b 1 = b n := by
  unfold bernstein
  rw [Finset.sum_range_succ]
  have h : ∀ i ∈ Finset.range n, b i * binom n 1 i = 0 := by
    intro i hi
    have hn := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
    simp [binom, zero_pow hn.ne']
  rw [Finset.sum_eq_zero h]
  simp [binom]

theorem bernstein_succ (n : ℕ) (b : ℕ → ℝ) (x : ℝ) :
    bernstein (n+1) b x = bernstein n (controlsStep x b) x := by
  change _ = bernstein n (fun i => (1-x)*b i + x*(fun j => b (j+1)) i) x
  rw [bernstein_affine]
  unfold bernstein
  rw [Finset.sum_range_succ' _ (n+1), Finset.sum_range_succ' (fun m => b m * binom n x m) n,
    Finset.sum_range_succ (fun m => b (m+1)*binom n x m) n, Finset.sum_range_succ _ n]
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have h : (∑ i ∈ Finset.range n, b (i+1)*binom (n+1) x (i+1)) =
      (∑ i ∈ Finset.range n, (1-x)*(b (i+1)*binom n x (i+1))) +
      ∑ i ∈ Finset.range n, x*(b (i+1)*binom n x i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have he : n-i = n-(i+1)+1 := by have := Finset.mem_range.mp hi; omega
    unfold binom
    rw [Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add, he, pow_succ, pow_succ]
    ring
  rw [h]
  simp only [binom, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_self, Nat.sub_zero, pow_zero, mul_one, pow_succ]
  ring

end ExactCycleTest
