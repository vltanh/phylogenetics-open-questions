module
public import HotReplica.Combine
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HotReplica
open MeasureTheory Set
open scoped Classical

theorem refresh {X : Type*} [MeasurableSpace X] (m : Measure X)
    (E : Set X) (hE : MeasurableSet E)
    (u v y r s t F : X → ℝ)
    {b beta x z D Z W c a P Q : ℝ}
    (hb : 0 ≤ b) (hbeta : b ≤ beta) (hx : x ≤ 0) (hz : z ≤ 0)
    (hu : ∀ i, -D ≤ u i ∧ u i ≤ 0) (hv : ∀ i, -D ≤ v i ∧ v i ≤ 0)
    (hy : ∀ i, y i ≤ 0) (hr : ∀ i, -D ≤ r i ∧ r i ≤ 0)
    (hs : ∀ i, -D ≤ s i ∧ s i ≤ 0) (ht : ∀ i, t i ≤ 0)
    (rule : ∀ i, F i =
      (accept b x (u i) * accept b (u i) (v i) * accept b (v i) (y i) *
        accept (beta-b) z (y i)) *
      (accept b z (r i) * accept b (r i) (s i) * accept b (s i) (t i)))
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hZ : a ≤ Z) (hW : a ≤ W) (hq : 0 ≤ Q)
    (int : IntegrableOn F E m)
    (iw : IntegrableOn (fun i => Real.exp (beta*y i)*Real.exp (b*t i)) E m)
    (heat : Z * W * Q = ∫ i in E, Real.exp (beta*y i)*Real.exp (b*t i) ∂m)
    (schedule : c * (∫ i in E, F i ∂m) ≤ P) :
    c * Real.exp (-(4*b*D)) * a^2 * Q ≤ P := by
  have minor (i : X) : Real.exp (-(4*b*D)) * (Real.exp (beta*y i)*Real.exp (b*t i)) ≤ F i := by
    have first := bridge hb hbeta hx hz (hu i) (hv i) (hy i)
    have last := bridge hb (le_refl b) hz hz (hr i) (hs i) (ht i)
    simp only [sub_self, accept, zero_mul, Real.exp_zero, min_self, mul_one] at last
    rw [rule, show -(4*b*D) = -(2*b*D) + -(2*b*D) by ring, Real.exp_add, mul_mul_mul_comm]
    exact mul_le_mul first last (by positivity) ((by positivity : (0:ℝ) ≤ _).trans first)
  have h := setIntegral_mono_on (iw.const_mul (Real.exp (-(4*b*D)))) int hE
    (fun i _ => minor i)
  rw [integral_const_mul, ← heat] at h
  apply le_trans _ schedule
  rw [mul_assoc, mul_assoc c]
  apply mul_le_mul_of_nonneg_left _ hc
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show a^2 ≤ Z*W by rw [sq]; exact mul_le_mul hZ hW ha (ha.trans hZ)) hq)
    (Real.exp_pos _).le

end HotReplica
