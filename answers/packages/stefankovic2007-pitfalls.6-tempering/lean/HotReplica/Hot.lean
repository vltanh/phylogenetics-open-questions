module
public import HotReplica.Cold
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HotReplica
open MeasureTheory Set
open scoped Classical

theorem acceptance {a x y : ℝ} (ha : 0 ≤ a) (hx : x ≤ 0) (hy : y ≤ 0) :
    Real.exp (a * y) ≤ accept a x y := by
  exact le_min (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha hy))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ha))

theorem bridge {b beta x u v y z D : ℝ}
    (hb : 0 ≤ b) (hbeta : b ≤ beta) (hx : x ≤ 0) (hz : z ≤ 0)
    (hu : -D ≤ u ∧ u ≤ 0) (hv : -D ≤ v ∧ v ≤ 0) (hy : y ≤ 0) :
    Real.exp (-(2*b*D)) * Real.exp (beta*y) ≤
      accept b x u * accept b u v * accept b v y * accept (beta-b) z y := by
  have h (r : ℝ) (hr : -D ≤ r ∧ r ≤ 0) (s : ℝ) (hs : s ≤ 0) :
      Real.exp (b * (-D)) ≤ accept b s r :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.1 hb)).trans (acceptance hb hs hr.2)
  calc
    _ = Real.exp (b*(-D)) * Real.exp (b*(-D)) * Real.exp (b*y) *
        Real.exp ((beta-b)*y) := by
      simp only [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      gcongr <;> try (unfold accept; positivity)
      · exact h u hu x hx
      · exact h v hv u hu.2
      · exact acceptance hb hv.2 hy
      · exact acceptance (sub_nonneg.mpr hbeta) hz hy

theorem volume {N : ℕ} {r : ℝ} (hr' : r ≤ 1)
    (h : 14 * (N : ℝ) * r ≤ 1) : (1 / 2 : ℝ) ≤ (1-r)^(7*N) := by
  have t := one_add_mul_le_pow (show -2 ≤ -r by linarith) (7*N)
  rw [← sub_eq_add_neg] at t
  push_cast at t
  linarith

theorem normalizer {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
    (w : X → ℝ) (U : Set X) {r : ℝ} (hU : MeasurableSet U)
    (hw : Integrable w m) (hn : ∀ x, 0 ≤ w x)
    (mass : r^7 / 15 ≤ m.real U) (near : ∀ x ∈ U, 1 / 2 ≤ w x) :
    r^7 / 30 ≤ ∫ x, w x ∂m := by
  calc
    _ ≤ m.real U * (1/2) := by linarith
    _ = ∫ _ in U, (1 / 2 : ℝ) ∂m := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in U, w x ∂m := setIntegral_mono_on (integrable_const _) hw.integrableOn hU near
    _ ≤ _ := setIntegral_le_integral hw (Filter.Eventually.of_forall hn)

end HotReplica
