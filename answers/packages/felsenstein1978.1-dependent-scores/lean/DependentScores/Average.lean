module
public import DependentScores.Process
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DependentScores
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

variable {K : X → X → ℝ} {p g h : X → ℝ}

theorem cumulative (po : poisson K p g h) (n : ℕ) (x : X) (t : Point X) (y : X) :
    total p g h 0 (initial x) = 0 ∧
    total p g h (n+1) (move K h t y) = total p g h n t + g t.last := by
  constructor
  · simp [total,initial]
  simp only [total,move,grad,Nat.cast_add,Nat.cast_one]
  linarith only [po t.last]

theorem run_mono (m : Model K p) (h : X → ℝ) (n : ℕ) {f r : Point X → ℝ}
    (le : ∀ t, f t ≤ r t) : run K p h n f ≤ run K p h n r := by
  induction n generalizing f r with
  | zero =>
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le _) (m.prob.1 x)
  | succ n ih =>
    rw [run,run]
    apply ih
    intro t
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le _) ((m.rows _).1 y)

theorem run_add (K : X → X → ℝ) (p h : X → ℝ) (n : ℕ) (f r : Point X → ℝ) :
    run K p h n (fun t => f t + r t) = run K p h n f + run K p h n r := by
  induction n generalizing f r with
  | zero => simp [run,mul_add,sum_add_distrib]
  | succ n ih =>
    rw [run,run,run,← ih]
    congr 1
    funext t
    simp [push,mul_add,sum_add_distrib]

theorem run_scale (K : X → X → ℝ) (p h : X → ℝ) (n : ℕ) (a : ℝ) (f : Point X → ℝ) :
    run K p h n (fun t => a * f t) = a * run K p h n f := by
  induction n generalizing f with
  | zero => simp [run,mul_left_comm a,mul_sum]
  | succ n ih =>
    rw [run,run,← ih]
    congr 1
    funext t
    simp [push,mul_left_comm a,mul_sum]

theorem run_const (m : Model K p) (h : X → ℝ) (n : ℕ) (a : ℝ) :
    run K p h n (fun _ => a) = a := by
  induction n with
  | zero => simp [run,← sum_mul,m.prob.2]
  | succ n ih =>
    rw [run]
    apply Eq.trans _ ih
    congr 1
    funext t
    simp [push,← sum_mul,(m.rows _).2]

theorem run_last (m : Model K p) (h : X → ℝ) (n : ℕ) (f : X → ℝ) :
    run K p h n (fun t => f t.last) = avg p f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [run]
    change run K p h n (fun t => avg (K t.last) f) = _
    rw [ih (fun x => avg (K x) f)]
    simp only [avg,mul_sum,← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← sum_mul,m.stat y]

theorem run_start (m : Model K p) (h : X → ℝ) (n : ℕ) (f : X → ℝ) :
    run K p h n (fun t => f t.start) = avg p f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run]
    rw [← ih]
    congr 1
    funext t
    simp [push,move,← sum_mul,(m.rows _).2]

end DependentScores
