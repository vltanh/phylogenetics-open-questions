module
public import StretchRates.Atoms
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StretchRates
open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

theorem identify (w p : I → ℝ) (v q : J → ℝ) (b c : ℝ)
    (hw : Law w) (hv : Law v) (mem : b ≠ 0) (var : variance w p ≠ 0)
    (N : ℕ) (n2 : 2 ≤ N) (size : Fintype.card I + Fintype.card J ≤ N+1)
    (data : ∀ n ≤ N, run w p b n = run v q c n)
    (gap : lag w p b = lag v q c) :
    b = c ∧ ∀ x, atom w p x = atom v q x := by
  have first := data 1 (by omega)
  have same : mean w p = mean v q := by
    simpa [run,mean,end_one w p b hw,end_one v q c hv] using first
  have denom := mul_ne_zero mem var
  rw [← repeat_two w p b hw,data 2 n2,same,repeat_two v q c hv] at denom
  have eq := recover w p b hw mem var
  rw [gap,same,data 2 n2,recover v q c hv (left_ne_zero_of_mul denom)
    (right_ne_zero_of_mul denom)] at eq
  subst c
  exact ⟨rfl,all_atoms w p v q N size (recover_moments w p v q b hw hv mem N data)⟩

theorem path_time (w r : I → ℝ) (t : ℝ) (normal : mean w r = 1) :
    mean w (fun i => -Real.log (1-2*discord (r i) t)) = t := by
  simp only [invert,mean,← mul_assoc,← sum_mul]
  change mean w r * t = t
  rw [normal,one_mul]

theorem scaled (w r : I → ℝ) (v s : J → ℝ) (t u : ℝ)
    (wr : mean w r = 1) (vs : mean v s = 1)
    (atoms : ∀ x, atom w (fun i => discord (r i) t) x =
      atom v (fun j => discord (s j) u) x) :
    t = u ∧ (t ≠ 0 → ∀ y, atom w r y = atom v s y) := by
  have eq := transform _ _ _ _ atoms (fun z => -Real.log (1-2*z))
  rw [path_time w r t wr,path_time v s u vs] at eq
  subst u
  refine ⟨rfl,?_⟩
  intro ne y
  have h := transform _ _ _ _ atoms (fun z => if -Real.log (1-2*z) / t = y then 1 else 0)
  simpa [atom,mean,invert,mul_ite,ne] using h

end StretchRates
