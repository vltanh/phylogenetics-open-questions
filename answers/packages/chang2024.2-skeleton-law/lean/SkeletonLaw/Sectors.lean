module
public import SkeletonLaw.Coefficients
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SkeletonLaw
open Finset Real Filter Topology
open scoped Classical

theorem total (P : ℕ → Profile) (W : ℝ → ℝ → ℕ → Window)
    (V : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (A B : ℝ) (p : 0 ≤ B) (q : B ≤ A)
    (eq : bridge P V a) (bounds : controls P W A B) :
    Tendsto (fun n => (∑ i ∈ range n, V n i) / refs n a) atTop (𝓝 (exp (B-A))) := by
  have t := transform P W V a A B p q eq bounds 1 zero_le_one le_rfl
  have r : mg A B 1 = exp (B-A) := by simp [mg,penalty]
  rw [r] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 1] with n h
  simp [series,normalized,Nat.sub_add_cancel h,sum_div]

theorem sector (P : ℕ → Profile) (W : ℝ → ℝ → ℕ → Window)
    (V : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (A B : ℝ) (p : 0 ≤ B) (q : B ≤ A)
    (eq : bridge P V a) (bounds : controls P W A B)
    (nonneg : ∀ n i, 0 ≤ V n i) (ha : ∀ i, 0 < a i) (k : ℕ) :
    Tendsto (fun n => V n k / refs n a) atTop (𝓝 (exp (-A)*B^k/k.factorial)) := by
  apply coefficients (normalized V a) A B p _ (transform P W V a A B p q eq bounds)
  intro n i
  exact div_nonneg (nonneg n i) (mul_nonneg (by positivity) (ha _).le)

theorem poisson (P : ℕ → Profile) (W : ℝ → ℝ → ℕ → Window)
    (V : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (A B : ℝ) (p : 0 ≤ B) (q : B ≤ A)
    (eq : bridge P V a) (bounds : controls P W A B)
    (nonneg : ∀ n i, 0 ≤ V n i) (ha : ∀ i, 0 < a i) (k : ℕ) :
    Tendsto (fun n => V n k / ∑ i ∈ range n, V n i) atTop
      (𝓝 (exp (-B)*B^k/k.factorial)) := by
  have t := sector P W V a A B p q eq bounds nonneg ha k
  have u := total P W V a A B p q eq bounds
  have e : exp (-A)*B^k/k.factorial / exp (B-A) = exp (-B)*B^k/k.factorial := by
    rw [show -B = -A - (B-A) by ring,exp_sub (-A) (B-A)]
    ring
  have g := t.div u (exp_ne_zero _)
  rw [e] at g
  apply g.congr
  intro n
  have nz : refs n a ≠ 0 := (mul_pos (by exact_mod_cast Nat.factorial_pos n) (ha _)).ne'
  exact div_div_div_cancel_right₀ nz _ _

theorem relative (P : ℕ → Profile) (W : ℝ → ℝ → ℕ → Window)
    (V : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (A B : ℝ) (p : 0 ≤ B) (q : B ≤ A)
    (eq : bridge P V a) (bounds : controls P W A B) :
    Tendsto (fun n => (∑ i ∈ range n, V n i) /
      (exp (B-A) * n.factorial * a (n-1))) atTop (𝓝 1) := by
  have t := (total P W V a A B p q eq bounds).div_const (exp (B-A))
  rw [div_self (exp_ne_zero _)] at t
  apply t.congr
  intro n
  unfold refs
  ring

end SkeletonLaw
