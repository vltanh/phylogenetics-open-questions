module
public import FairLCS.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace FairLCS
open Finset
open scoped Classical

variable {ι : Type}

theorem turn_turn (i : ι) (x : Cube ι) : turn i (turn i x) = x := by
  ext j
  by_cases h : j = i <;> simp [turn, h]

theorem sgn_turn (i k : ι) (x : Cube ι) :
    sgn (turn i x) k = if k = i then -sgn x k else sgn x k := by
  by_cases h : k = i
  · subst k
    cases hx : x i <;> simp [sgn, turn, hx]
  · simp [sgn, turn, h]

@[simp] theorem sgn_sq (x : Cube ι) (i : ι) : sgn x i ^ 2 = 1 := by
  simp [sgn, apply_ite (· ^ 2)]

@[simp] theorem sgn_abs (x : Cube ι) (i : ι) : |sgn x i| = 1 := by
  simp [sgn, apply_ite abs]

theorem grad_same (f : Cube ι → ℝ) (i : ι) (x : Cube ι) :
    grad f i (turn i x) = grad f i x := by
  simp [grad, sgn_turn, turn_turn, sub_eq_add_neg]
  ring

variable [Fintype ι]

theorem av_eq {f g : Cube ι → ℝ} (h : ∀ x, f x = g x) : av f = av g := by
  rw [funext h]

theorem av_le {f g : Cube ι → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem av_const (c : ℝ) : av (fun _ : Cube ι => c) = c := by
  simp [av, mul_comm]

theorem av_add (f g : Cube ι → ℝ) :
    av (fun x => f x + g x) = av f + av g := by
  simp [av, sum_add_distrib, add_div]

theorem av_sub (f g : Cube ι → ℝ) :
    av (fun x => f x - g x) = av f - av g := by
  simp [av, sum_sub_distrib, sub_div]

theorem av_mul (c : ℝ) (f : Cube ι → ℝ) :
    av (fun x => c * f x) = c * av f := by
  simp [av, ← mul_sum, mul_div_assoc]

theorem av_sum {κ : Type} [Fintype κ] (f : κ → Cube ι → ℝ) :
    av (fun x => ∑ i, f i x) = ∑ i, av (f i) := by
  unfold av
  rw [sum_comm, sum_div]

theorem av_invol (u : Cube ι → Cube ι) (hu : Function.Involutive u) (f : Cube ι → ℝ) :
    av (fun x => f (u x)) = av f := by
  unfold av
  congr 1
  exact Fintype.sum_equiv (hu.toPerm) _ _ fun _ => rfl

theorem av_turn (i : ι) (f : Cube ι → ℝ) :
    av (fun x => f (turn i x)) = av f := av_invol _ (turn_turn i) _

theorem av_abs {f h : Cube ι → ℝ} (hp : ∀ x, |f x| ≤ h x) : |av f| ≤ av h := by
  unfold av
  rw [abs_div, abs_of_nonneg (show (0:ℝ) ≤ Fintype.card (Cube ι) by positivity)]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => hp i)) (by positivity)

omit [Fintype ι] in
theorem grad_abs {f : Cube ι → ℝ} (reg : Regular f) (i : ι) (x : Cube ι) :
    |grad f i x| ≤ 1 := by
  simpa [grad, abs_mul] using reg i x

theorem bounded_sq {u : ℝ} (h : |u| ≤ 1) : u^2 ≤ 1 := by
  simpa using sq_le_sq.mpr (show |u| ≤ |(1 : ℝ)| by simpa)

theorem flat_pos {f : Cube ι → ℝ} (reg : Regular f) (i : ι) : 0 ≤ flat f i := by
  unfold flat
  have l := av_le (fun x => bounded_sq (grad_abs reg i x))
  rw [av_const] at l
  exact sub_nonneg.mpr l

end FairLCS
