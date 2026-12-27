module
public import DependentScores.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DependentScores
open Finset
open scoped Classical

variable {n : ℕ}

private lemma state_count (i : Fin n) : (0 : ℝ) < n := by
  exact_mod_cast Nat.zero_lt_of_lt i.isLt

private lemma reset_mass (e : ℝ) (i : Fin n) : (∑ j, reset e i j) = 1 := by
  have hn := state_count i
  simp only [reset, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq, mem_univ, ite_true]
  field_simp
  ring

theorem pair_law (a b : ℝ) (i j : Fin n) :
    pair a b i j = reset (a*b) i j := by
  calc
    _ = (∑ x, reset a i x) * ((1-b)/n) + reset a i j * b := by
      unfold pair
      conv_lhs => enter [2, x, 2]; unfold reset
      simp [mul_add, sum_add_distrib, ← sum_mul, mul_ite]
    _ = _ := by
      rw [reset_mass]
      unfold reset
      split <;> ring

private def centered (i j : Fin n) : ℝ := if i = j then (n:ℝ)-1 else -1

private lemma scaled_pair (a b : ℝ) (i j : Fin n) :
    (n:ℝ) * pair a b i j = 1 + centered i j * (a*b) := by
  have hn := state_count i
  rw [pair_law, reset, centered, mul_add, mul_div_cancel₀ _ hn.ne']
  split <;> ring

private lemma first_moment (e : ℝ) (i : Fin n) :
    (∑ j, reset e i j * centered i j) = ((n:ℝ)-1)*e := by
  have hn := state_count i
  have expand (j : Fin n) : reset e i j * centered i j =
      (if i = j then reset e i j * n else 0) - reset e i j := by
    unfold centered
    split <;> ring
  simp_rw [expand]
  rw [sum_sub_distrib, reset_mass, sum_ite_eq, ite_eq_left (mem_univ i)]
  rw [reset, ite_eq_left rfl]
  field_simp
  ring

private lemma second_moment (e : ℝ) (i : Fin n) :
    (∑ j, reset e i j * centered i j ^ 2) = ((n:ℝ)-1)*(1+((n:ℝ)-2)*e) := by
  have expand (j : Fin n) : reset e i j * centered i j ^ 2 =
      reset e i j * centered i j * ((n:ℝ)-2) + reset e i j * ((n:ℝ)-1) := by
    unfold centered
    split <;> ring
  simp_rw [expand]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, first_moment, reset_mass]
  ring

private lemma scaled_cross (a b c d e : ℝ) (i : Fin n) :
    (n:ℝ)^2 * cross a b c d e i =
    1 + ((n:ℝ)-1)*e*(a*c+b*d) + ((n:ℝ)-1)*(1+((n:ℝ)-2)*e)*(a*b*c*d) := by
  have expand (j : Fin n) :
      (n:ℝ)^2 * (reset e i j * pair a c i j * pair b d i j) =
      reset e i j + reset e i j * centered i j * (a*c+b*d) +
        reset e i j * centered i j ^ 2 * (a*b*c*d) := by
    calc
      _ = reset e i j * (n * pair a c i j) * (n * pair b d i j) := by ring
      _ = _ := by rw [scaled_pair, scaled_pair]; ring
  rw [cross, mul_sum]
  simp_rw [expand]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul,
    reset_mass, first_moment, second_moment]

private lemma scaled_agree (a b c d e : ℝ) (i : Fin n) :
    (n:ℝ)^2 * agree a b c d e i = (1+((n:ℝ)-1)*(a*b)) * (1+((n:ℝ)-1)*(c*d)) := by
  have expand (j : Fin n) :
      (n:ℝ)^2 * (reset e i j * pair a b i i * pair c d j j) =
      reset e i j * ((1+((n:ℝ)-1)*(a*b)) * (1+((n:ℝ)-1)*(c*d))) := by
    calc
      _ = reset e i j * (n * pair a b i i) * (n * pair c d j j) := by ring
      _ = _ := by simp [scaled_pair, centered, mul_assoc]
  rw [agree, mul_sum]
  simp_rw [expand]
  rw [← sum_mul, reset_mass, one_mul]

theorem support_gap (a b c d e : ℝ) (i : Fin n) :
    agree a b c d e i - cross a b c d e i = gap n a b c d e := by
  have hn := state_count i
  apply mul_left_cancel₀ (pow_ne_zero 2 hn.ne')
  rw [mul_sub, scaled_agree, scaled_cross, gap]
  field_simp
  ring

theorem rival_gap (a b c d e : ℝ) (i : Fin n) :
    cross a b c d e i - cross a b d c e i =
      ((n:ℝ)-1)/n^2*e*(a-b)*(c-d) := by
  have hn := state_count i
  apply mul_left_cancel₀ (pow_ne_zero 2 hn.ne')
  rw [mul_sub, scaled_cross, scaled_cross]
  field_simp
  ring

end DependentScores
