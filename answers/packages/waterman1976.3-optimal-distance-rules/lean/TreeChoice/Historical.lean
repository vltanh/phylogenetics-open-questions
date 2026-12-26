module
public import TreeChoice.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeChoice
open Finset
open scoped Classical

set_option maxRecDepth 4096 in
theorem sellers :
    edit w1 w2 = 2 ∧ edit w1 w3 = 4 ∧ edit w1 w4 = 4 ∧
    edit w2 w3 = 3 ∧ edit w2 w4 = 4 ∧ edit w3 w4 = 2 := by
  decide +kernel

theorem nonadditive :
    edit w1 w2 + edit w3 w4 < edit w1 w4 + edit w2 w3 ∧
      edit w1 w4 + edit w2 w3 < edit w1 w3 + edit w2 w4 := by
  obtain ⟨h,i,j,k,l,m⟩ := sellers
  omega

theorem stability (x y z u v w e ε : ℝ)
    (split : x + 2*e ≤ y ∧ x + 2*e ≤ z)
    (dist : |u-x| ≤ 2*ε ∧ |v-y| ≤ 2*ε ∧ |w-z| ≤ 2*ε)
    (radius : 2*ε < e) : u < v ∧ u < w := by
  simp only [abs_le] at dist
  constructor <;> linarith

theorem jc_inverse (d : ℝ) :
    -(3/4) * Real.log (1 - (4/3) * (3/4 * (1-Real.exp (-(4/3)*d)))) = d := by
  rw [show (1 - (4/3) * (3/4 * (1-Real.exp (-(4/3)*d)))) =
    Real.exp (-(4/3)*d) by ring, Real.log_exp]
  ring


theorem table_order (f : ℝ → ℕ) (mono : Monotone f) (one : f 15.75 = 2) :
    f 14.92 ≠ 8 := by
  have h := mono (show (14.92:ℝ) ≤ 15.75 by norm_num)
  omega

end TreeChoice
