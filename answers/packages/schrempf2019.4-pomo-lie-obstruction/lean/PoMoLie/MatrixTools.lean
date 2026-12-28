import PoMoLie.Defs
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.SplitIfs

noncomputable section
open scoped BigOperators

namespace PoMoLie.ClosureTools

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Square (I : Type*) := Matrix I I ℝ

def Closed (L : Submodule ℝ (Square I)) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, A * B - B * A ∈ L

/-- An elementary row-source rate matrix, including zero when `u = v`. -/
def edge (u v : I) : Square I := Matrix.single u v 1 - Matrix.single u u 1

@[simp] theorem edge_self (u : I) : edge u u = 0 := by simp [edge]

theorem edge_square (u v : I) (h : u ≠ v) : edge u v * edge u v = -edge u v := by
  simp [edge, mul_sub, sub_mul, h.symm] <;> abel

theorem edge_sandwich (u v : I) (A : Square I) :
    edge u v * A * edge u v = (A v u - A u u) • edge u v := by
  simp only [edge, sub_mul, mul_sub, Matrix.single_mul_mul_single, one_mul, mul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  split_ifs <;> ring

/-- A nonzero-trace rank-one control separates its left and right products from brackets. -/
theorem right_mul_mem (L : Submodule ℝ (Square I)) (hc : Closed L)
    (E A : Square I) (hE : E ∈ L) (hA : A ∈ L)
    (hEE : E * E = -E) (c : ℝ) (hEAE : E * A * E = c • E) : E * A ∈ L := by
  have hC := hc E hE A hA
  have hCC := hc E hE (E * A - A * E) hC
  have hdouble : E * (E * A - A * E) - (E * A - A * E) * E =
      -(E * A) - A * E - (2*c) • E := by
    calc
      _ = (E * E) * A - E * A * E - (E * A * E - A * (E * E)) := by
        noncomm_ring
      _ = _ := by
        rw [hEE, hEAE]
        simp only [neg_mul, mul_neg]
        ext i j
        simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        ring
  have hformula : E * A =
      (1/2 : ℝ) • ((E * A - A * E) -
        (E * (E * A - A * E) - (E * A - A * E) * E)) - c • E := by
    rw [hdouble]
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hformula]
  exact L.sub_mem (L.smul_mem _ (L.sub_mem hC hCC)) (L.smul_mem _ hE)

theorem edge_right_mul_mem (L : Submodule ℝ (Square I)) (hc : Closed L)
    (u v : I) (A : Square I) (hE : edge u v ∈ L) (hA : A ∈ L) :
    edge u v * A ∈ L := by
  by_cases h : u = v
  · subst v
    simpa using L.zero_mem
  · exact right_mul_mem L hc (edge u v) A hE hA (edge_square u v h)
      (A v u - A u u) (edge_sandwich u v A)

theorem edge_path (u v w : I) (huv : u ≠ v) (hwu : w ≠ u) :
    edge u v * edge v w - edge v w * edge u v + edge u v = edge u w := by
  by_cases hvw : v = w
  · subst w
    simp
  · simp [edge, mul_sub, sub_mul, huv, huv.symm, hwu, Ne.symm hvw] <;> abel

theorem edge_path_mem (L : Submodule ℝ (Square I)) (hc : Closed L)
    (u v w : I) (huv : u ≠ v) (hwu : w ≠ u)
    (hu : edge u v ∈ L) (hv : edge v w ∈ L) : edge u w ∈ L := by
  rw [← edge_path u v w huv hwu]
  exact L.add_mem (hc _ hu _ hv) hu

end PoMoLie.ClosureTools
