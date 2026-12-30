module

public import MixedTopology.Defs

@[expose] public noncomputable section

namespace MixedTopology.Proof
open Finset

theorem count_ineq (n : ℕ) (hn : 3 ≤ n) :
    (0:ℝ) ≤ outside n ∧ outside n < 3/n ∧ outside n + 3/n ≤ 1 := by
  have ht : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hx : (0:ℝ) < n := by linarith
  have h1 : (0:ℝ) < n-1 := by linarith
  have h2 : (0:ℝ) ≤ n-3 := by linarith
  have h3 : (0:ℝ) ≤ (n-3:ℝ)*(n-4) := by
    rcases Nat.eq_or_lt_of_le hn with e|e
    · subst n
      norm_num
    · have h4 : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n from e)
      exact mul_nonneg h2 (by linarith)
  unfold outside
  refine ⟨by positivity,?_,?_⟩
  · field_simp
    linarith
  · field_simp
    linarith

theorem pulse_mass (n : ℕ) (h : ℝ) (hn : 3 ≤ n) :
    stay n h + h * outside n + h * 6 / (n*(n-1:ℝ)) = 1 := by
  have ht : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hx : (0:ℝ) < n := by linarith
  have h1 : (0:ℝ) < n-1 := by linarith
  unfold stay outside
  field_simp
  ring

theorem dominance (n : ℕ) (h : ℝ) (hn : 3 ≤ n) (ha : 0 ≤ h) (hb : h < 1) :
    h * outside n < stay n h := by
  have a := mul_le_mul_of_nonneg_left (count_ineq n hn).2.2 ha
  unfold stay
  rw [mul_add, ← mul_div_assoc, mul_comm h (3:ℝ)] at a
  linarith

theorem pulse_step {I : Type*} [Fintype I] (n : ℕ) (M : I → I → ℝ)
    (h : ℝ) (hn : 3 ≤ n) (hm : Rows n M) (x : I → ℝ) (i : I) :
    stay n h * (1/3 + x i) + h * (∑ j, M i j * (1/3 + x j)) +
      h * 2 / (n*(n-1:ℝ)) = 1/3 + pulse n M h x i := by
  simp only [mul_add,sum_add_distrib,← sum_mul,hm.2,pulse]
  have hh := pulse_mass n h hn
  unfold stay at *
  field_simp at *
  ring_nf at *
  linarith

end MixedTopology.Proof
