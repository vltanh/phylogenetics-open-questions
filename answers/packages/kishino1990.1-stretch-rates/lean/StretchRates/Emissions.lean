module
public import StretchRates.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StretchRates
open Finset
open scoped Classical

variable {A V : Type} [Fintype A] [Fintype V]

theorem report_law (g : Bool ⊕ V → ℝ) (a : A → ℝ)
    (G : Law g) (H : Law a) : Law (report g a) := by
  constructor
  · rintro (x|y)
    · exact mul_nonneg (add_nonneg (G.1 _) (G.1 _)) (H.1 x)
    · exact G.1 _
  · rw [Fintype.sum_sum_type]
    have h := G.2
    rw [Fintype.sum_sum_type,Fintype.sum_bool] at h
    simpa [report,← mul_sum,H.2,constantMass] using h

theorem report_test (g : Bool ⊕ V → ℝ) (a : A → ℝ) (v : V → ℝ) :
    ∑ x, report g a x * Sum.elim (fun _ => 0) v x =
    ∑ y, g y * Sum.elim (fun _ => 0) v y := by
  simp [Fintype.sum_sum_type,report]

theorem binary_law (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) (x : Bool) :
    Law (binary r t x) := by
  constructor
  · intro y
    have h : Real.exp (-r*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    unfold binary
    split
    · positivity
    · linarith
  · rw [Fintype.sum_bool]
    cases x <;> norm_num [binary] <;> ring

theorem series (r t u : ℝ) (x z : Bool) :
    ∑ y, binary r t x y * binary r u y z = binary r (t+u) x z := by
  rw [Fintype.sum_bool]
  cases x <;> cases z <;> norm_num [binary,mul_add,Real.exp_add] <;> ring

theorem pair_rate (r t u : ℝ) (x : Bool) :
    ∑ y, binary r t x y * binary r u x (!y) = discord r (t+u) := by
  rw [Fintype.sum_bool]
  cases x <;> norm_num [binary,discord,mul_add,Real.exp_add] <;> ring

theorem invert (r t : ℝ) : -Real.log (1-2*discord r t) = r*t := by
  have h : 1-2*discord r t = Real.exp (-r*t) := by unfold discord; ring
  rw [h,Real.log_exp]
  ring

end StretchRates
