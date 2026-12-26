module
public import DoubleHits.Identify
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DoubleHits
open Finset
open scoped Classical

theorem pattern (r s all3 pair apart : ℝ) (three : all3 = r^2)
    (pairs : pair + 3*all3 = 2*r+s) (total : pair + all3 + apart = 1) :
    (1-r) + r*(2/3) = 1-r/3 ∧
    apart + 2/3*pair + 2/9*all3 = 1-(2*r+s)/3+2/9*r^2 ∧
    2/3*pair = 2/3*(2*r+s-3*r^2) ∧
    2/3*pair + 4/9*all3 = 2/3*(2*r+s) - 14/9*r^2 := by
  constructor
  · ring
  subst all3
  exact ⟨by linarith,by linarith,by linarith⟩

theorem gap_inverse (u q b r s : ℝ) (var : q ≠ u) (mem : b ≠ 0)
    (one : r = same u q b 1) (two : s = same u q b 2) :
    let beta := (s-u)/(r-u)
    beta = b ∧ u+(r-u)/beta = q := by
  intro beta
  subst r s
  have e : beta = b := by
    dsimp [beta,same]
    rw [pow_one,add_sub_cancel_left,add_sub_cancel_left]
    exact (div_eq_iff (mul_ne_zero (sub_ne_zero.mpr var) mem)).mpr (by ring)
  rw [e,same,pow_one,add_sub_cancel_left,mul_div_cancel_right₀ _ mem]
  exact ⟨rfl,by ring⟩

variable {I S K : Type} [Fintype I] [Fintype S] [Fintype K]

theorem matrix (w : S → ℝ) (active : S → I → Bool) (q b : ℝ) (P : K → K → ℝ) :
    ∃ A : Full S I K → Full S I K → ℝ,
      globalStep w active q b P = fun f x => avg (A x) f := by
  let T := globalStep w active q b P
  let one (z y : Full S I K) : ℝ := if y = z then 1 else 0
  refine ⟨fun x z => T (one z) x, ?_⟩
  funext f x
  have decomp (y : Full S I K) : f y = ∑ z, one z y * f z := by simp [one]
  have fact (a t c : ℝ) : mix b (a*c) (t*c) = mix b a t*c := by unfold mix; ring
  change T f x = ∑ z, T (one z) x * f z
  conv_lhs => rw [show f = fun y => ∑ z, one z y * f z from funext decomp]
  have plus (l r : Full S I K → ℝ) :
      mix b (∑ z, l z) (∑ z, r z) = ∑ z, mix b (l z) (r z) := by
    rw [mix,mul_sum,mul_sum,← sum_add_distrib]
    rfl
  simp only [T,globalStep,avg_sum,plus]
  apply sum_congr rfl
  intro z _
  have mul {J : Type} [Fintype J] (v g : J → ℝ) (c : ℝ) :
      avg v (fun j => g j*c) = avg v g * c := by simp only [avg,sum_mul,mul_assoc]
  simp only [mul,fact]

end DoubleHits
