module
public import DependentScores.Strict
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DependentScores
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

variable {K : X → X → ℝ} {p g h : X → ℝ}

theorem boundary_lower (m : Model K p) (g h : X → ℝ) (B : ℝ)
    (span : ∀ i j, |h i - h j| ≤ B) (tie : avg p g = 0) (n : ℕ)
    (long : 4*B^2 ≤ n * avg p (variance K h)) :
    n * avg p (variance K h) / 4 ≤ run K p h n (fun t => total p g h n t ^ 2) := by
  have e (t : Point X) : t.value^2 ≤ 2 * total p g h n t ^ 2 + 2*B^2 := by
    have le := abs_le.mp (span t.start t.last)
    have b := sq_le_sq' le.1 le.2
    simp only [total,tie,mul_zero,zero_add]
    linarith only [sq_nonneg (t.value + 2*(h t.start - h t.last)),b]
  have z := run_mono m h n e
  rw [second m,run_add,run_const m,run_scale] at z
  linarith

theorem boundary_upper (m : Model K p) (g h : X → ℝ) (B : ℝ)
    (span : ∀ i j, |h i - h j| ≤ B) (tie : avg p g = 0) (n : ℕ) (hn : 0 < n) :
    run K p h n (fun t => total p g h n t ^ 4) ≤ 40*B^4*(n:ℝ)^2 := by
  have e (t : Point X) : total p g h n t ^ 4 ≤ 8 * t.value^4 + 8*B^4 := by
    have le := abs_le.mp (span t.start t.last)
    have b := sq_le_sq' le.1 le.2
    let a := h t.start - h t.last
    simp only [total,tie,mul_zero,zero_add]
    have a2 : (a+t.value)^2 ≤ 2*(a^2+t.value^2) := by nlinarith [sq_nonneg (a-t.value)]
    have a4 := mul_le_mul a2 a2 (sq_nonneg _) (by positivity)
    change (a+t.value)^4 ≤ _
    change a^2 ≤ _ at b
    linarith only [a4,sq_nonneg (a^2-t.value^2),mul_le_mul b b (sq_nonneg _) (sq_nonneg _)]
  apply le_trans (run_mono m h n e)
  rw [run_add,run_scale,run_const m]
  have z : (1:ℝ) ≤ n := by exact_mod_cast hn
  have zn : (1:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  linarith only [fourth m h B (bounded m h B span) n,
    mul_le_mul_of_nonneg_left zn (show 0 ≤ B^4 by positivity)]

private lemma one_sided (a x : ℝ) (ha : 0 ≤ a) :
    a^2*x^2 ≤ x^4 + a^3*x + 2*a^4*(if x < 0 then 1 else 0) := by
  split
  · linarith only [sq_nonneg (x^2-a^2),sq_nonneg (a*x+a^2/2),show 0 ≤ a^4 by positivity]
  next z =>
    have hx := le_of_not_gt z
    rcases le_total a x with e|e
    · linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha e 2) (sq_nonneg x),
        show 0 ≤ a^3*x by positivity]
    · linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ a^2*x by positivity),
        show 0 ≤ x^4 by positivity]

theorem boundary_prob (m : Model K p) (g h : X → ℝ) (B : ℝ)
    (span : ∀ i j, |h i - h j| ≤ B) (tie : avg p g = 0) (n : ℕ) (hn : 0 < n)
    (long : 4*B^2 ≤ n * avg p (variance K h)) (b : 0 < B)
    (v : 0 < avg p (variance K h)) :
    (avg p (variance K h))^2 / (5120*B^4) ≤
      run K p h n (event fun t => total p g h n t < 0) := by
  let a := Real.sqrt (320*B^4*n / avg p (variance K h))
  have asq : a^2 = 320*B^4*n / avg p (variance K h) := Real.sq_sqrt (by positivity)
  have a4 : a^4 = (320*B^4*n / avg p (variance K h))^2 := by rw [← asq]; ring
  have e := run_mono m h n (fun t => one_sided a (total p g h n t) (Real.sqrt_nonneg _))
  rw [run_scale,run_add,run_add,run_scale K p h n (a^3),total_mean m,tie,mul_zero,
    mul_zero,add_zero,run_scale K p h n (2*a^4)] at e
  have le := (mul_le_mul_of_nonneg_left (boundary_lower m g h B span tie n long)
    (sq_nonneg a)).trans (e.trans (add_le_add_left (boundary_upper m g h B span tie n hn) _))
  rw [asq,a4] at le
  unfold event
  have pn : (0:ℝ) < n := by positivity
  field_simp at le ⊢
  linarith only [le]

theorem no_variance (m : Model K p) (g h : X → ℝ) (B : ℝ)
    (span : ∀ i j, |h i - h j| ≤ B) (tie : avg p g = 0)
    (flat : avg p (variance K h) = 0) (n : ℕ) :
    1 ≤ (B+2) * run K p h n (event fun t => total p g h n t < 1) := by
  have e (t : Point X) :
      1 ≤ total p g h n t + t.value^2 + (B+2)*event (fun z => total p g h n z < 1) t := by
    unfold event
    split
    · simp only [total,tie,mul_zero,zero_add]
      linarith only [sq_nonneg (t.value+1/2),(abs_le.mp (span t.start t.last)).1]
    next le => linarith [sq_nonneg t.value]
  have r := run_mono m h n e
  rw [run_const m,run_add,run_add,total_mean m,second m,run_scale,flat,tie] at r
  simpa only [mul_zero,add_zero,zero_add] using r

end DependentScores
