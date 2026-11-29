module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section

open Finset

namespace GDLCollision

noncomputable section

/-- Coefficient of `1 / ((1-q*z)*(1-w*z)^2)`. -/
def weightedConvolution (q w : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * w ^ j * q ^ (m - j)

/-- Coefficient of `z*(1+q*z)/((1-q*z)*(1-w*z)^2)`, at `z^(m+1)`. -/
def momentCoeff (q w : ℝ) (m : ℕ) : ℝ :=
  2 * weightedConvolution q w m - ((m : ℝ) + 1) * w ^ m

theorem weightedConvolution_zero (q w : ℝ) : weightedConvolution q w 0 = 1 := by
  simp [weightedConvolution]

theorem weightedConvolution_succ (q w : ℝ) (m : ℕ) :
    weightedConvolution q w (m + 1) =
      q * weightedConvolution q w m + ((m : ℝ) + 2) * w ^ (m + 1) := by
  simp only [weightedConvolution]
  rw [sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one]
  rw [mul_sum]
  have hsum : (∑ j ∈ range (m + 1), ((j : ℝ) + 1) * w ^ j * q ^ (m + 1 - j)) =
      ∑ j ∈ range (m + 1), q * (((j : ℝ) + 1) * w ^ j * q ^ (m - j)) := by
    apply sum_congr rfl
    intro j hj
    have hjm : j ≤ m := by have := mem_range.mp hj; omega
    rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ]
    ring1
  rw [hsum]
  simp only [Nat.cast_add, Nat.cast_one]
  ring1

theorem weightedConvolution_scaled (q w : ℝ) (m : ℕ) :
    (w - q) ^ 2 * weightedConvolution q w m =
      q ^ (m + 2) - ((m : ℝ) + 2) * q * w ^ (m + 1) +
        ((m : ℝ) + 1) * w ^ (m + 2) := by
  induction m with
  | zero => simp [weightedConvolution_zero]; ring1
  | succ m ih =>
    rw [weightedConvolution_succ]
    calc
      _ = q * ((w - q) ^ 2 * weightedConvolution q w m) +
          (w - q) ^ 2 * (((m : ℝ) + 2) * w ^ (m + 1)) := by ring1
      _ = _ := by rw [ih]; simp only [Nat.cast_add, Nat.cast_one]; simp only [pow_succ]; ring1

theorem momentCoeff_scaled (q w : ℝ) (m : ℕ) :
    (w - q) ^ 2 * momentCoeff q w m =
      2 * q * (q ^ (m + 1) - w ^ (m + 1)) +
        (q + w) * (w - q) * ((m : ℝ) + 1) * w ^ m := by
  simp only [momentCoeff]
  calc
    _ = 2 * ((w - q) ^ 2 * weightedConvolution q w m) -
        (w - q) ^ 2 * (((m : ℝ) + 1) * w ^ m) := by ring1
    _ = _ := by rw [weightedConvolution_scaled]; simp only [pow_succ]; ring1

theorem momentCoeff_zero (q w : ℝ) : momentCoeff q w 0 = 1 := by
  simp [momentCoeff, weightedConvolution_zero]; ring1

theorem momentCoeff_succ (q w : ℝ) (m : ℕ) :
    momentCoeff q w (m + 1) = q * momentCoeff q w m +
      ((m : ℝ) + 1) * q * w ^ m + ((m : ℝ) + 2) * w ^ (m + 1) := by
  simp only [momentCoeff, weightedConvolution_succ, Nat.cast_add, Nat.cast_one]
  ring1

theorem weightedConvolution_diagonal (q : ℝ) (m : ℕ) :
    2 * weightedConvolution q q m =
      ((m : ℝ) + 1) * ((m : ℝ) + 2) * q ^ m := by
  induction m with
  | zero => simp [weightedConvolution_zero]
  | succ m ih =>
    rw [weightedConvolution_succ]
    calc
      _ = q * (2 * weightedConvolution q q m) +
          2 * (((m : ℝ) + 2) * q ^ (m + 1)) := by ring1
      _ = _ := by rw [ih]; simp only [Nat.cast_add, Nat.cast_one]; simp only [pow_succ]; ring1

theorem momentCoeff_diagonal (q : ℝ) (m : ℕ) :
    momentCoeff q q m = ((m : ℝ) + 1) ^ 2 * q ^ m := by
  rw [momentCoeff, weightedConvolution_diagonal]
  ring1

end
end GDLCollision
