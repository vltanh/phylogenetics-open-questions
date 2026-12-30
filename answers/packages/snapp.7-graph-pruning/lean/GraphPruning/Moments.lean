module

public import GraphPruning.MomentDefs

@[expose] public noncomputable section

namespace GraphPruning.Proof
open Finset

theorem block_deriv (r w : ℕ) (x : ℝ) : HasDerivAt (block r w) (slope r w x) x := by
  have a := (hasDerivAt_pow r x).mul (((hasDerivAt_id' x).const_sub 1).fun_pow w)
  convert a using 1
  · rfl
  unfold slope block
  ring

theorem slope_deriv (r w : ℕ) (x : ℝ) : HasDerivAt (slope r w) (curvature r w x) x :=
  ((block_deriv (r-1) w x).const_mul (r:ℝ)).sub ((block_deriv r (w-1) x).const_mul (w:ℝ))

theorem spend_red (r w : ℕ) (x : ℝ) :
    x*r*block (r-1) w x = r*block r w x := by
  cases r with
  | zero => simp
  | succ j => simp [block,pow_succ]; ring

theorem spend_white (r w : ℕ) (x : ℝ) :
    (1-x)*w*block r (w-1) x = w*block r w x := by
  cases w with
  | zero => simp
  | succ j => simp [block,pow_succ]; ring

theorem reset_identity (u v : ℝ) (r w : ℕ) (x : ℝ) :
    resetPart u v r w x = (u*(1-x) - v*x)*slope r w x := by
  unfold resetPart slope
  linear_combination (u+v) * spend_red r w x + (u+v) * spend_white r w x

theorem move_identity (r w : ℕ) (x y : ℝ) :
    movePart r w x y = (y-x)*slope r w x := by
  unfold movePart slope
  linear_combination spend_red r w x + spend_white r w x

theorem branch_identity (s : ℝ) (r w : ℕ) (x : ℝ) :
    |s| * branchPart (decide (0 < s)) r w x = s*x*(1-x)*slope r w x := by
  have a : block (r+1) w x = x * block r w x := by unfold block; rw [pow_succ]; ring
  have b : block r (w+1) x = (1-x) * block r w x := by unfold block; rw [pow_succ]; ring
  by_cases h : 0 < s
  · simp only [branchPart, h, decide_true, ↓reduceIte, abs_of_pos h, a,b,slope]
    linear_combination -s*(1-x) * spend_red r w x + s*x * spend_white r w x
  · simp only [branchPart, h, decide_false, Bool.false_eq_true, ↓reduceIte,
      abs_of_nonpos (le_of_not_gt h), a,b,slope]
    linear_combination -s*(1-x) * spend_red r w x + s*x * spend_white r w x

theorem merge_identity (r w : ℕ) (x : ℝ) :
    mergePart r w x = x*(1-x)*curvature r w x/2 := by
  have hr : x*r*((r-1:ℕ):ℝ)*block (r-1-1) w x =
      (r:ℝ)*(r-1:ℝ)*block (r-1) w x := by
    cases r with
    | zero => simp
    | succ j =>
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      linear_combination ((j:ℝ)+1) * spend_red j w x
  have hw : (1-x)*w*((w-1:ℕ):ℝ)*block r (w-1-1) x =
      (w:ℝ)*(w-1:ℝ)*block r (w-1) x := by
    cases w with
    | zero => simp
    | succ j =>
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      linear_combination ((j:ℝ)+1) * spend_white r j x
  have hc : x*(1-x)*r*w*block (r-1) (w-1) x = (r:ℝ)*w*block r w x := by
    linear_combination x*r * spend_white (r-1) w x + (w:ℝ) * spend_red r w x
  unfold mergePart curvature slope
  congr 1
  linear_combination -(1-x) * hr - x * hw + 2 * hc +
    ((r:ℝ)-1) * spend_red r w x + ((w:ℝ)-1) * spend_white r w x

theorem moment_generator (r w : ℕ) (x u v c s : ℝ) :
    c * mergePart r w x + resetPart u v r w x +
        |s| * branchPart (decide (0 < s)) r w x =
      c / 2 * x * (1-x) * curvature r w x + oneCarrierDrift x u v s * slope r w x := by
  rw [merge_identity, reset_identity, branch_identity]
  unfold oneCarrierDrift
  ring

end GraphPruning.Proof
