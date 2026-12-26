module
public import RateHull.Star
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RateHull
open Finset
open scoped Classical

theorem productLoss {x y : ℝ} (x1 : x ≤ 1) (y1 : y ≤ 1) :
    1 - x*y ≤ 1-x + (1-y) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr x1) (sub_nonneg.mpr y1)]

theorem noJump {x y z H : ℝ} (hx : 0 ≤ x)
    (le : y ≤ 1) (det : z ≤ x*y) (stay : H ≤ 1-x) :
    H ≤ 1-z := by
  linarith [mul_le_of_le_one_right hx le]

theorem defect {m : ℕ} {s : ℝ} (low : -1 ≤ s)
    (fixed : m = 0 → s = 1) (single : m = 1 → s = 0) :
    1-s ≤ (m : ℝ) := by
  by_cases z : m = 0
  · simp [fixed z,z]
  by_cases o : m = 1
  · simp [single o,o]
  have h : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  linarith

theorem defectMean {I : Type} [Fintype I] (w s : I → ℝ) (m : I → ℕ)
    (pos : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (low : ∀ i, -1 ≤ s i) (fixed : ∀ i, m i = 0 → s i = 1)
    (single : ∀ i, m i = 1 → s i = 0) :
    1-mix w s ≤ mix w (fun i => m i) := by
  unfold mix
  rw [← mass,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  linarith [mul_le_mul_of_nonneg_left (defect (low i) (fixed i) (single i)) (pos i)]

theorem offDiagonal {x y H γ : ℝ} (x1 : x ≤ 1) (y1 : y ≤ 1)
    (pos : 0 ≤ γ) (first : γ*(1-x) ≤ H) (second : γ*(1-y) ≤ H) :
    γ*(1-x*y) ≤ 2*H := by
  linarith [mul_le_mul_of_nonneg_left (productLoss x1 y1) pos]

theorem inclusion {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (sub : c ≤ a+b) :
    1-Real.exp (-2*c) ≤ (1-Real.exp (-2*a)) + (1-Real.exp (-2*b)) := by
  have low := Real.exp_le_exp.mpr (show -2*a + -2*b ≤ -2*c by linarith)
  rw [Real.exp_add] at low
  have q := productLoss (Real.exp_le_one_iff.mpr (show -2*a ≤ 0 by linarith))
    (Real.exp_le_one_iff.mpr (show -2*b ≤ 0 by linarith))
  linarith

theorem cross {a b c A B C γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (sub : c ≤ a+b)
    (pos : 0 ≤ γ) (left : γ*(1-Real.exp (-2*a)) ≤ 2*A)
    (right : γ*(1-Real.exp (-2*b)) ≤ 2*B)
    (lower : C ≤ 1-Real.exp (-2*c)) : γ*C ≤ 2*(A+B) := by
  linarith [mul_le_mul_of_nonneg_left (lower.trans (inclusion ha hb sub)) pos]

theorem average {I : Type} [Fintype I] (w A B C : I → ℝ) (γ : ℝ)
    (pos : ∀ i, 0 ≤ w i) (h : ∀ i, γ * C i ≤ 2 * (A i + B i)) :
    γ * mix w C ≤ 2 * (mix w A + mix w B) := by
  unfold mix
  rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  exact sum_le_sum (fun i _ => by nlinarith [mul_le_mul_of_nonneg_left (h i) (pos i)])

theorem lawAverage {I : Type} [MeasurableSpace I] (μ : MeasureTheory.Measure I)
    (A B C : I → ℝ) (γ : ℝ)
    (a : MeasureTheory.Integrable A μ) (b : MeasureTheory.Integrable B μ)
    (c : MeasureTheory.Integrable C μ)
    (h : ∀ᵐ i ∂μ, γ * C i ≤ 2 * (A i + B i)) :
    γ * (∫ i, C i ∂μ) ≤ 2 * ((∫ i, A i ∂μ) + ∫ i, B i ∂μ) := by
  have m := MeasureTheory.integral_mono_ae (c.const_mul γ) ((a.add b).const_mul 2) h
  simpa only [MeasureTheory.integral_const_mul, MeasureTheory.integral_add a b,
    Pi.add_apply] using m

theorem margin {γ A B C L U V : ℝ} (pos : 0 ≤ γ)
    (l : L ≤ C) (u : A ≤ U) (v : B ≤ V)
    (gap : 2*(U+V) < γ*L) :
    ¬ γ*C ≤ 2*(A+B) := by
  linarith [mul_le_mul_of_nonneg_left l pos]

end RateHull
