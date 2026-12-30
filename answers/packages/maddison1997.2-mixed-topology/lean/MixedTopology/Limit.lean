module

public import MixedTopology.Identify

@[expose] public noncomputable section

namespace MixedTopology.Proof
open Finset

theorem pulse_repeat {I : Type*} [Fintype I] (M : I → I → ℝ)
    (hm : Rows 3 M) (x : I → ℝ) (h : ℝ) (t : ℕ) (i : I) :
    panel 3 M h x t i = (1-h)^t * x i := by
  have hz (j : I) : M i j = 0 := by
    have hh := single_le_sum (f:= M i) (fun u _ => hm.1 i u) (mem_univ j)
    rw [hm.2] at hh
    norm_num [outside] at hh
    exact le_antisymm hh (hm.1 i j)
  induction t with
  | zero => simp [panel]
  | succ t ih =>
    simp only [panel, pulse, hz, zero_mul, sum_const_zero, mul_zero, add_zero, ih, stay, pow_succ]
    norm_num
    ring

theorem confounding (b : Bool) :
    signal 0 (1/2) 1 b = signal (1/2) (1/5) 1 b := by
  cases b <;> norm_num [signal, amplitude]

theorem span_one (d q e r : ℝ) (b : Bool)
    (a : (1-3*d/4)*(1-q) = (1-3*e/4)*(1-r)) :
    signal d q 1 b = signal e r 1 b := by
  simp only [signal,amplitude,pow_one,a]

theorem equal_panels {I : Type*} [Fintype I] (n : ℕ) (M : I → I → ℝ) (h : ℝ)
    (T : I → Bool) (t : ℕ) :
    panel n M h (profile 0 (1/2) T (fun _ => 1)) t =
      panel n M h (profile (1/2) (1/5) T (fun _ => 1)) t := by
  have e : profile 0 (1/2) T (fun _ => 1) = profile (1/2) (1/5) T (fun _ => 1) :=
    funext fun i => confounding (T i)
  rw [e]

end MixedTopology.Proof
