import Quartet.Transform
import Quartet.Moments
import Quartet.Hardness
import Quartet.Trees

namespace Quartet
open Moments

/-- Constructive energy cutoff on the projected Boolean cube. No probabilistic
or hypercontractive axiom is used. Cubes can be searched by conditional means. -/
theorem exists_above_of_energy {n} (p : Poly n) (t : ℚ) (ht : 0 < t)
    (hdegree : bounded n 4 p) (hmean : avg n (eval n p) = 0)
    (hlarge : (82*t)^2 ≤ mass 1 n p) : ∃ x, t < eval n p x := by
  classical
  let f := eval n p
  let v := mass 1 n p
  let m := avg n (fun x => f x^3)
  have hbound : m^2 ≤ 81^2*v^3 := third_bound n p hdegree
  have hs : -(81:ℚ)^2*v^3 ≤ m*|m| := by
    rcases le_or_gt 0 m with h|h
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg m]
    · rw [abs_of_neg h]; nlinarith
  have hp := cubic_positive v m t ht hlarge hs
  have h2 : avg n (fun x => f x^2) = v := second n p
  have hid : avg n (fun x => (f x-t)*(t*f x+v)^2) = t*(v^2+t*m-t^2*v) := by
    calc
      _ = avg n (fun x => t^2*f x^3 + 1*
        ((2*t*v-t^3)*f x^2 + 1*((v^2-2*t^2*v)*f x + 1*(-t*v^2)))) := by congr 1; funext x; ring
      _ = _ := by rw [avg_comb, avg_comb, avg_comb, avg_const, h2]; have hm : avg n f = 0 := hmean; rw [hm]; dsimp [m]; ring
  by_contra! h
  have hneg := avg_nonneg (n:=n) (fun x => mul_nonneg (sub_nonneg.mpr (h x)) (sq_nonneg (t*f x+v)))
  have hsign : avg n (fun x => (t-f x)*(t*f x+v)^2) = -avg n (fun x => (f x-t)*(t*f x+v)^2) := by
    have h' := avg_comb (n:=n) (-1) 0 (fun x => (f x-t)*(t*f x+v)^2) (fun _ => 0)
    simp at h'; rw [← h']; congr 1; funext x; ring
  rw [hsign,hid] at hneg
  exact (not_le_of_gt (mul_pos ht hp)) (by linarith)

end Quartet
