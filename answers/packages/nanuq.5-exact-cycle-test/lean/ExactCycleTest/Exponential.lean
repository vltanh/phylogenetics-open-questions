module

public import ExactCycleTest.Statistic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

theorem binary_exp (u t : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : 0 ≤ t) :
    1-u + u*Real.exp t ≤ Real.exp (u*t + t^2/8) := by
  let A (x : ℝ) := u*Real.exp x
  let Z (x : ℝ) := 1-u + A x
  have hz (x : ℝ) : 0 < Z x := by
    unfold Z A
    rcases hu.eq_or_lt with h|h
    · simp [← h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu') (mul_pos h (Real.exp_pos x))
  have hA (x : ℝ) : HasDerivAt A (A x) x := (Real.hasDerivAt_exp x).const_mul u
  have hZ (x : ℝ) : HasDerivAt Z (A x) x := (hA x).const_add _
  let g (x : ℝ) := u+x/4 - A x/Z x
  have hg (x : ℝ) : HasDerivAt g (1/4 - (A x * Z x - A x * A x)/(Z x)^2) x :=
    (((hasDerivAt_id' x).div_const 4).const_add u).sub ((hA x).div (hZ x) (hz x).ne')
  have hg' : Monotone g := by
    apply monotone_of_hasDerivAt_nonneg hg
    intro x
    change (0:ℝ) ≤ 1/4 - (A x * Z x - A x * A x)/(Z x)^2
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (sq_pos_of_pos (hz x))]
    nlinarith [sq_nonneg (Z x - 2*A x)]
  let f (x : ℝ) := u*x+x^2/8-Real.log (Z x)
  have hf (x : ℝ) : HasDerivAt f (g x) x := by
    have hv := (((hasDerivAt_id' x).const_mul u).add
      (((hasDerivAt_id' x).pow 2).div_const 8)).sub ((hZ x).log (hz x).ne')
    convert hv using 1
    unfold g
    norm_num
    ring
  have hf' : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).hasDerivWithinAt)
    intro x hx
    have h := hg' (show 0 ≤ x from interior_subset hx)
    simpa [g, A, Z] using h
  apply (Real.log_le_iff_le_exp (hz t)).mp
  have := hf' (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) (show t ∈ Set.Ici (0:ℝ) from ht) ht
  simpa [f, A, Z, sub_nonneg] using this

end ExactCycleTest
