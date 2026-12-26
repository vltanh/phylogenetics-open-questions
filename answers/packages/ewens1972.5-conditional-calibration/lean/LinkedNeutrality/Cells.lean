module
public import LinkedNeutrality.Tilt
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LinkedNeutrality
open Finset
open scoped Classical

theorem recombine (s t d r : ℝ) (i j : Bool) :
    (1-r)*cell s t d i j + r*cell s t 0 i j = cell s t ((1-r)*d) i j := by
  cases i <;> cases j <;> simp [cell] <;> ring

theorem mutate (s t d r u : ℝ) (i j : Bool) :
    (∑ a : Bool, ∑ b : Bool, cell s t ((1-r)*d) a b * replaceBit u a i * replaceBit u b j)
      = linked s t d u r i j := by
  cases i <;> cases j <;>
    simp [cell, replaceBit, linked, flip] <;> ring

theorem diagonal (f u r : ℝ) :
    linked f f (f*(1-f)) u r true true = sameBits f u r ∧
    linked f f (f*(1-f)) u r true false = offBits f u r ∧
    linked f f (f*(1-f)) u r false true = offBits f u r ∧
    linked f f (f*(1-f)) u r false false = sameBits (1-f) u r := by
  simp [linked, flip, cell, sameBits, offBits, margin]
  repeat' apply And.intro
  all_goals ring

theorem recover (p : Bool × Bool → ℝ) (hp : total p = 1) (u r : ℝ) (hu : u < 1/2) (hr : r < 1) :
    let s := p (true,true) + p (true,false)
    let t := p (true,true) + p (false,true)
    let d := p (true,true) - s*t
    ∀ i j, linked ((s-u)/(1-2*u)) ((t-u)/(1-2*u)) (d/((1-r)*(1-2*u)^2)) u r i j
      = p (i,j) := by
  intro s t d i j
  have pos : 0 < 1-2*u := by linarith
  have denom : 0 < (1-r)*(1-2*u)^2 := mul_pos (sub_pos.mpr hr) (sq_pos_of_pos pos)
  have undo (a : ℝ) : flip u ((a-u)/(1-2*u)) = a := by
    rw [flip, mul_div_cancel₀ _ pos.ne', add_sub_cancel]
  rw [linked, undo, undo, mul_div_cancel₀ _ denom.ne']
  simp only [total, Fintype.sum_prod_type, Fintype.sum_bool] at hp
  cases i <;> cases j <;> simp [cell, d, s, t] <;> linarith

end LinkedNeutrality
