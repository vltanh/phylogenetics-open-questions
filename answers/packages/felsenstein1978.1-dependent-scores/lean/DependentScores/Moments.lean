module
public import DependentScores.Average
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DependentScores
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

variable {K : X → X → ℝ} {p g h : X → ℝ}

theorem centered (rows : ∀ x, law (K x)) (h : X → ℝ) (x : X) :
    (∑ y, K x y * grad K h x y) = 0 := by
  simp [grad,mul_sub,sum_sub_distrib,← sum_mul,(rows x).2,avg]

theorem mean_zero (m : Model K p) (h : X → ℝ) (n : ℕ) :
    run K p h n Point.value = 0 := by
  induction n with
  | zero => simp [run,initial]
  | succ n ih =>
    rw [run]
    apply Eq.trans _ ih
    congr 1
    funext t
    simp only [push,move,mul_add,sum_add_distrib,← sum_mul,(m.rows _).2,one_mul,
      centered m.rows,add_zero]

theorem total_mean (m : Model K p) (g h : X → ℝ) (n : ℕ) :
    run K p h n (total p g h n) = n * avg p g := by
  unfold total
  simp only [sub_eq_add_neg,← neg_one_mul (h (Point.last _))]
  rw [run_add,run_add,run_add,run_scale K p h n (-1),run_const m,run_last m,run_start m,
    mean_zero m]
  ring

theorem second (m : Model K p) (h : X → ℝ) (n : ℕ) :
    run K p h n (fun t => t.value^2) = n * avg p (variance K h) := by
  induction n with
  | zero => simp [run,initial]
  | succ n ih =>
    have e : push K h (fun t => t.value^2) =
        fun t => t.value^2 + variance K h t.last := by
      funext t
      simp only [push,move,add_sq,mul_add,sum_add_distrib]
      have z : (∑ y, K t.last y * (2*t.value * grad K h t.last y)) = 0 := by
        simp_rw [mul_left_comm (K t.last _) (2*t.value)]
        rw [← mul_sum,centered m.rows,mul_zero]
      rw [z,add_zero,← sum_mul,(m.rows _).2,one_mul]
      rfl
    rw [run,e,run_add,ih,run_last m]
    push_cast
    ring

theorem var_bounds (m : Model K p) (h : X → ℝ) (B : ℝ)
    (inc : ∀ i j, |grad K h i j| ≤ B) :
    0 ≤ avg p (variance K h) ∧ avg p (variance K h) ≤ B^2 := by
  constructor
  · exact sum_nonneg fun x _ => mul_nonneg (m.prob.1 _) (sum_nonneg fun y _ =>
      mul_nonneg ((m.rows x).1 _) (sq_nonneg _))
  apply le_trans _ (show ∑ x, p x * B^2 ≤ B^2 by rw [← sum_mul,m.prob.2,one_mul])
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (m.prob.1 x)
  apply le_trans _ (show ∑ y, K x y * B^2 ≤ B^2 by rw [← sum_mul,(m.rows x).2,one_mul])
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp (inc x y)).1
    (abs_le.mp (inc x y)).2) ((m.rows x).1 _)

private lemma poly (x d B : ℝ) (e : |d| ≤ B) :
    (x+d)^4 ≤ x^4 + 8*B^2*x^2 + 3*B^4 + 4*x^3*d := by
  have le := sq_le_sq' (abs_le.mp e).1 (abs_le.mp e).2
  have h := mul_le_mul le le (sq_nonneg _) (sq_nonneg _)
  linarith only [sq_nonneg (x*d-d^2),h,mul_le_mul_of_nonneg_left le (sq_nonneg x)]

theorem fourth (m : Model K p) (h : X → ℝ) (B : ℝ)
    (inc : ∀ i j, |grad K h i j| ≤ B) (n : ℕ) :
    run K p h n (fun t => t.value^4) ≤ 4*B^4*(n:ℝ)^2 := by
  induction n with
  | zero => simp [run,initial]
  | succ n ih =>
    have e (t : Point X) : push K h (fun t => t.value^4) t ≤
        t.value^4 + 8*B^2*t.value^2 + 3*B^4 := by
      let x := t.value
      let a := x^4 + 8*B^2*x^2 + 3*B^4
      calc
        _ ≤ ∑ y, K t.last y * (a + 4*x^3 * grad K h t.last y) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (poly _ _ _ (inc t.last y))
            ((m.rows t.last).1 _)
        _ = a := by
          simp only [mul_add,sum_add_distrib,← sum_mul,(m.rows _).2,one_mul]
          simp_rw [mul_left_comm (K t.last _) (4*x^3)]
          rw [← mul_sum,centered m.rows,mul_zero,add_zero]
    rw [run]
    apply le_trans (run_mono m h n e)
    rw [run_add,run_add,run_const m,run_scale,second m]
    push_cast
    linarith only [ih,show 0 ≤ B^4 by positivity,
      mul_le_mul_of_nonneg_left (var_bounds m h B inc).2 (show (0:ℝ) ≤ B^2*n by positivity)]

end DependentScores
