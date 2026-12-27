module

public import GTRQuarnets.Model
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets

namespace F81

variable {X : Type} [Fintype X]
  {pi : X → ℝ} {f g : X → ℝ} {s t : ℝ}

theorem transition [DecidableEq X] (pi : X → ℝ) (s : ℝ) (f : X → ℝ) (x : X) :
    ∑ y, kernel pi s x y * f y = step pi s f x := by
  simp only [kernel, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, mul_assoc]
  simp [step, avg, ← Finset.mul_sum]
  ring

theorem stochastic [DecidableEq X] (mass : ∑ x, pi x = 1) (x : X) (s : ℝ) :
    ∑ y, kernel pi s x y = 1 := by
  simpa [step, avg, mass] using transition pi s (fun _ => 1) x

omit [Fintype X] in
theorem detailed_balance [DecidableEq X] (pi : X → ℝ) (s : ℝ) (x y : X) :
    pi x * kernel pi s x y = pi y * kernel pi s y x := by
  by_cases h : x = y
  · subst y
    rfl
  · simp [kernel, h, Ne.symm h]
    ring

omit [Fintype X] in
theorem strict_entries [DecidableEq X] (pos : ∀ x, 0 < pi x) (lo : 0 < s) (hi : s < 1)
    (x y : X) : 0 < kernel pi s x y := by
  have a := sub_pos.mpr hi
  have b := pos y
  unfold kernel
  split <;> positivity

theorem avg_linear (pi f g : X → ℝ) (a b : ℝ) :
    avg pi (fun x => a * f x + b * g x) = a * avg pi f + b * avg pi g := by
  simp only [avg, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem avg_const (mass : ∑ x, pi x = 1) (c : ℝ) : avg pi (fun _ => c) = c := by
  rw [avg, ← Finset.sum_mul, mass, one_mul]

theorem avg_step (mass : ∑ x, pi x = 1) (s : ℝ) (f : X → ℝ) :
    avg pi (step pi s f) = avg pi f := by
  have h : step pi s f = fun x => s * f x + (1 - s) * avg pi f := by
    funext x
    unfold step
    ring
  rw [h, avg_linear pi f (fun _ => avg pi f), avg_const mass]
  ring

theorem step_linear (pi f g : X → ℝ) (a b s : ℝ) (x : X) :
    step pi s (fun y => a * f y + b * g y) x =
      a * step pi s f x + b * step pi s g x := by
  simp only [step, avg_linear]
  ring

theorem step_const (mass : ∑ x, pi x = 1) (s c : ℝ) (x : X) :
    step pi s (fun _ => c) x = c := by
  simp [step, avg_const mass]

theorem compose (mass : ∑ x, pi x = 1) (s t : ℝ) (f : X → ℝ) :
    step pi s (step pi t f) = step pi (s * t) f := by
  funext x
  rw [step, avg_step mass]
  unfold step
  ring

theorem reverse (pi : X → ℝ) (s : ℝ) (f g : X → ℝ) :
    avg pi (fun x => f x * step pi s g x) =
      avg pi (fun x => step pi s f x * g x) := by
  have aux (a b : X → ℝ) :
      avg pi (fun x => a x * step pi s b x) =
      (1 - s) * avg pi b * avg pi a + s * avg pi (fun x => a x * b x) := by
    rw [← avg_linear]
    congr 1
    funext x
    unfold step
    ring
  rw [aux]
  conv_rhs => enter [2,x]; rw [mul_comm]
  rw [aux]
  have e : (fun x => g x * f x) = (fun x => f x * g x) := by
    funext x
    ring
  rw [e]
  ring

theorem length_of_attenuation (hs : 0 < s) (hs' : s < 1) :
    ∃ t : ℝ, 0 < t ∧ Real.exp (-t) = s := by
  refine ⟨-Real.log s, neg_pos.mpr (Real.log_neg hs hs'), ?_⟩
  rw [neg_neg, Real.exp_log hs]

end F81

end GTRQuarnets
