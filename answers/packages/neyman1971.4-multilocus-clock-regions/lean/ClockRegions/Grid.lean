module
public import ClockRegions.Blocks
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {n : ℕ}

theorem grid_entry (r h t : ℝ) (i j : Fin n → ℕ) (k a : Fin n) :
    nodes r h a ^ i k * sisters r h t a ^ j k =
      Real.exp (-r * degree i j t k) * basis i j h t k a := by
  simp only [nodes, sisters, basis, Matrix.vandermonde_apply, ← Real.exp_natCast_mul,
    ← Real.exp_add, degree]
  congr 1
  ring

theorem grid_moment (r h t : ℝ) (i j : Fin n → ℕ) (w : Fin n → ℝ) (k : Fin n) :
    moment w (nodes r h) (sisters r h t) (i k) (j k) =
      Real.exp (-r * degree i j t k) * (basis i j h t).mulVec w k := by
  simp only [moment, Matrix.mulVec, dotProduct, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_assoc, grid_entry]
  ring

theorem distinct (i j : Fin n → ℕ) (t h : ℝ) (pos : 0 < h)
    (inj : Function.Injective (degree i j t)) : (basis i j h t).det ≠ 0 := by
  rw [basis, Matrix.det_vandermonde_ne_zero_iff]
  intro k a eq
  exact inj (mul_left_cancel₀ (neg_ne_zero.mpr pos.ne') (Real.exp_injective eq))

theorem continuous_basis (i j : Fin n → ℕ) (h : ℝ) :
    Continuous (basis i j h) := by
  apply continuous_matrix
  intro k a
  simp only [basis, Matrix.vandermonde_apply, degree]
  fun_prop


theorem distinct_degrees (i j : Fin n → ℕ) (t : ℝ) (irr : Irrational t)
    (index : ∀ x y, i x = i y → j x = j y → x = y) :
    Function.Injective (degree i j t) := by
  intro x y eq
  unfold degree at eq
  have same : j x = j y := by
    by_contra h
    have hn : (j x : ℝ) - j y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    apply irr.ne_rational ((i y : ℤ) - i x) ((j x : ℤ) - j y)
    push_cast
    rw [eq_div_iff hn]
    linarith
  apply index x y _ same
  rw [same] at eq
  exact Nat.cast_inj.mp (add_right_cancel eq)

theorem sites (s a b r t : ℝ) :
    let y := Real.exp (-r*t/2)
    let z := Real.exp (-r*(2-t)/2)
    ((1+s*z)*(1+a*y)*(1+b*y)+(1-s*z)*(1-a*y)*(1-b*y))/16 =
      term ⟨1/8,(s*a+s*b)/8,(a*b)/8⟩ (Real.exp (-r)) (Real.exp (-r*t)) := by
  have h : Real.exp (-r) = Real.exp (-r*(2-t)/2) * Real.exp (-r*t/2) := by
    rw [← Real.exp_add]; congr 1; ring
  have g : Real.exp (-r*t) = Real.exp (-r*t/2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  simp only [term, h, g]
  ring

end ClockRegions
