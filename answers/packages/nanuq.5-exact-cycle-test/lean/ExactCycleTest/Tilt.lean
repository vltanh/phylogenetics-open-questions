module

public import ExactCycleTest.Exponential
public import ExactCycleTest.Saturated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

theorem freq_sum (p : CF) (S : Finset Axis) :
    freq p S = ∑ i, if i ∈ S then p i else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

theorem loss_subset (p q : CF) (hp : simplex p) (hq : simplex q) :
    ∃ S : Finset Axis, lossL1 p q = 2 * (freq p S - freq q S) := by
  let S := Finset.univ.filter fun j => q j ≤ p j
  refine ⟨S, ?_⟩
  rw [freq_sum, freq_sum]
  have h (i : Axis) :
      |p i-q i| = 2*((if i ∈ S then p i else 0) - (if i ∈ S then q i else 0)) - (p i-q i) := by
    by_cases hi : q i ≤ p i
    · simp [S, hi, abs_of_nonneg (sub_nonneg.mpr hi)]
      ring
    · simp [S, hi, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hi))]
  unfold lossL1
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, hq.2, sub_self, sub_zero]

theorem tilt_nonneg (p : CF) (S : Finset Axis) (t : ℝ) (hp : simplex p) (i : Axis) :
    0 ≤ tilt p S t i := mul_nonneg (hp.1 _) (Real.exp_pos _).le

theorem tilt_total (p : CF) (S : Finset Axis) (t : ℝ) (hp : simplex p) (ht : 0 ≤ t) :
    (∑ i, tilt p S t i) ≤ 1 := by
  have hi (i : Axis) : tilt p S t i =
      (p i + (if i ∈ S then p i else 0)*(Real.exp t-1)) *
        (Real.exp (freq p S*t + t^2/8))⁻¹ := by
    unfold tilt
    rw [Real.exp_sub, div_eq_mul_inv]
    split
    · ring
    · rw [Real.exp_zero]; ring
  simp only [hi, ← Finset.sum_mul, Finset.sum_add_distrib, ← freq_sum, hp.2]
  rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  have h₀ : 0 ≤ freq p S := Finset.sum_nonneg fun _ _ => hp.1 _
  have h₁ : freq p S ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg hp.1).trans_eq hp.2
  linarith [binary_exp _ t h₀ h₁ ht]

theorem tilt_likelihood (n : ℕ) (y : Counts) (hn : 0 < n) (hy : (∑ i, y i) = n)
    (p : CF) (S : Finset Axis) (t : ℝ) :
    likelihood (tilt p S t) y = likelihood p y *
      Real.exp (n * (t*(freq (empirical n y) S - freq p S) - t^2/8)) := by
  unfold tilt likelihood
  simp only [mul_pow, ← Real.exp_natCast_mul, Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  have he : (∑ i, (y i : ℝ)*(if i ∈ S then t else 0)) =
      (n:ℝ)*freq (empirical n y) S*t := by
    rw [freq_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    split
    · rw [empirical, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    · ring
  simp only [mul_sub, Finset.sum_sub_distrib, he, ← Finset.sum_mul, ← Nat.cast_sum, hy]
  ring

theorem tail_change (n : ℕ) (y : Counts) (hn : 0 < n) (hy : (∑ i, y i) = n)
    (p : CF) (S : Finset Axis) (d : ℝ) (hp : simplex p) (hd : 0 ≤ d)
    (hs : d ≤ 2*(freq (empirical n y) S - freq p S)) :
    likelihood p y ≤ likelihood (tilt p S (2*d)) y * falloff n d := by
  rw [tilt_likelihood n y hn hy, falloff, mul_assoc, ← Real.exp_add]
  apply le_mul_of_one_le_right (lik_nonneg _ _ hp.1)
  rw [Real.one_le_exp_iff]
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (mul_nonneg hd (sub_nonneg.mpr hs))
  linarith

theorem pointwise_decay (n : ℕ) (y : Counts) (hn : 0 < n) (hy : (∑ i, y i) = n)
    (p : CF) (d : ℝ) (hp : simplex p) (hd : 0 ≤ d)
    (hs : d ≤ lossL1 (empirical n y) p) :
    likelihood p y / likelihood (empirical n y) y ≤ falloff n d := by
  obtain ⟨S,he⟩ := loss_subset _ _ (empirical_simplex n y hn hy) hp
  rw [div_le_iff₀ (empirical_pos n y hn), mul_comm]
  apply le_trans (tail_change _ _ hn hy _ _ _ hp hd (hs.trans_eq he))
  have ht := tilt_total p S (2*d) hp (by linarith)
  exact mul_le_mul_of_nonneg_right (saturated_max n y hn hy _
    (tilt_nonneg _ _ _ hp) ht) (Real.exp_pos _).le

end ExactCycleTest
