module
public import DependentScores.Moments
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DependentScores
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

variable {K : X → X → ℝ} {p g h : X → ℝ}

theorem bounded (m : Model K p) (h : X → ℝ) (B : ℝ)
    (span : ∀ i j, |h i - h j| ≤ B) :
    ∀ i j, |grad K h i j| ≤ B := by
  intro i j
  have e : grad K h i j = ∑ y, K i y * (h j - h y) := by
    rw [grad]
    simp [mul_sub,sum_sub_distrib,← sum_mul,(m.rows i).2,avg]
  rw [e]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ (show (∑ y, K i y * B) ≤ B by rw [← sum_mul,(m.rows i).2,one_mul])
  apply sum_le_sum
  intro y _
  rw [abs_mul,abs_of_nonneg ((m.rows i).1 y)]
  exact mul_le_mul_of_nonneg_left (span j y) ((m.rows i).1 y)

theorem strict_bound (m : Model K p) (g h : X → ℝ) (B : ℝ)
    (span : ∀ i j, |h i - h j| ≤ B) (n : ℕ)
    (large : B < n * avg p g) :
    run K p h n (event fun t => total p g h n t ≤ 0) ≤
      4*B^4*(n:ℝ)^2 / (n * avg p g - B)^4 := by
  apply (le_div_iff₀ (pow_pos (sub_pos.mpr large) 4)).mpr
  rw [mul_comm,← run_scale]
  apply le_trans _ (fourth m h B (bounded m h B span) n)
  apply run_mono m
  intro t
  unfold event
  split
  next e =>
    rw [mul_one]
    unfold total at e
    have z : n * avg p g - B ≤ -t.value := by
      linarith only [e,(abs_le.mp (span t.start t.last)).1]
    simpa only [show (-t.value)^4 = t.value^4 by ring] using pow_le_pow_left₀ (sub_pos.mpr large).le z 4
  rw [mul_zero]
  positivity

theorem quadratic_tail (m : Model K p) (g h : X → ℝ) (B : ℝ)
    (span : ∀ i j, |h i - h j| ≤ B) (n : ℕ)
    (pos : 0 < n * avg p g) (large : 2*B ≤ n * avg p g) :
    run K p h n (event fun t => total p g h n t ≤ 0) ≤
      (64 * B^4 / (avg p g)^4) / (n:ℝ)^2 := by
  have hn : (0:ℝ) < n := by
    by_contra! e
    rw [le_antisymm e (Nat.cast_nonneg n),zero_mul] at pos
    exact lt_irrefl _ pos
  have hg : 0 < avg p g := pos_of_mul_pos_right pos hn.le
  apply le_trans (strict_bound m g h B span n (by linarith))
  calc
    _ ≤ 4 * B^4 * (n:ℝ)^2 / (n * avg p g / 2)^4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) _)
    _ = _ := by field_simp; ring

end DependentScores
