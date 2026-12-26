module

public import ReversibleTriples.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ReversibleTriples

open MeasureTheory
open scoped BigOperators

/-- Lemma 2.1(a): the finite transform has an exact resonance branch. -/
theorem integral_laplaceWindow (z h : ℝ) :
    (∫ u in (0 : ℝ)..h, Real.exp (-z * u)) = laplaceWindow z h := by
  by_cases hz : z = 0
  · simp [laplaceWindow, hz]
  · rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hz)]
    simp only [integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
    simp only [laplaceWindow, if_neg hz, inv_neg]
    ring

/-- Lemma 2.1(b): the apparent singularity is removable jointly in `(z,h)`. -/
theorem continuous_laplaceWindow :
    Continuous (fun p : ℝ × ℝ => laplaceWindow p.1 p.2) := by
  have hEq : (fun p : ℝ × ℝ => laplaceWindow p.1 p.2) =
      (fun p : ℝ × ℝ => ∫ u in (0 : ℝ)..p.2, Real.exp (-p.1 * u)) := by
    funext p
    exact (integral_laplaceWindow p.1 p.2).symm
  rw [hEq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (by fun_prop) continuous_snd

/-- Lemma 2.1(c): positivity does not require a positive spectral denominator. -/
theorem laplaceWindow_nonneg {z h : ℝ} (hh : 0 ≤ h) :
    0 ≤ laplaceWindow z h := by
  rw [← integral_laplaceWindow]
  exact intervalIntegral.integral_nonneg_of_forall hh (fun u => (Real.exp_pos _).le)

/-- Lemma 2.1(d): absorb damping before computing a potentially negative
spectral difference. Both sides agree at resonance as well. -/
theorem decayBridge_eq (u v h : ℝ) :
    decayBridge u v h = Real.exp (-v * h) * laplaceWindow (u - v) h := by
  by_cases huv : u = v
  · subst u
    simp [decayBridge, laplaceWindow, mul_comm]
  · have hne : u - v ≠ 0 := sub_ne_zero.mpr huv
    unfold decayBridge laplaceWindow
    rw [if_neg huv, if_neg hne]
    have he : Real.exp (-v * h) * Real.exp (-(u - v) * h) = Real.exp (-u * h) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← mul_div_assoc, mul_sub, mul_one, he]

/-- Lemma 2.1(e): exchanging the two decay rates preserves the bridge. -/
theorem decayBridge_symm (u v h : ℝ) : decayBridge u v h = decayBridge v u h := by
  by_cases huv : u = v
  · subst u; rfl
  · have hvu : v ≠ u := Ne.symm huv
    simp only [decayBridge, if_neg huv, if_neg hvu]
    have hden : v - u = -(u - v) := by ring
    have hnum : Real.exp (-u * h) - Real.exp (-v * h) =
        -(Real.exp (-v * h) - Real.exp (-u * h)) := by ring
    rw [hden, hnum, neg_div_neg_eq]

/-- Lemma 2.1(f): the bridge is nonnegative throughout the physical domain. -/
theorem decayBridge_nonneg (u v : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ decayBridge u v h := by
  rw [decayBridge_eq]
  exact mul_nonneg (Real.exp_pos _).le (laplaceWindow_nonneg hh)

/-- The elementary improper integral used in every above-root waiting time. -/
theorem integral_decay {d : ℝ} (hd : 0 < d) :
    (∫ u : ℝ in Set.Ioi 0, Real.exp (-d * u)) = 1 / d := by
  rw [integral_exp_mul_Ioi (a := -d) (by linarith) 0]
  simp

/-- A weighted exponential waiting time, with arbitrary finite prefactor. -/
theorem integral_affine_decay (c E : ℝ) {d : ℝ} (hd : 0 < d) :
    (∫ u : ℝ in Set.Ioi 0, c * Real.exp (-(E + d * u))) =
      c * Real.exp (-E) / d := by
  have heq : (fun u : ℝ => c * Real.exp (-(E + d * u))) =
      (fun u : ℝ => (c * Real.exp (-E)) * Real.exp (-d * u)) := by
    funext u
    rw [show -(E + d * u) = -E + (-d * u) by ring, Real.exp_add]
    ring
  rw [heq, integral_const_mul, integral_decay hd]
  ring

/-- Explicitly combine the exponential density and a conditional moment.
This proves the density simplification; it is not assumed. -/
theorem integral_density_affine (c E d : ℝ) (h : 0 < c + d) :
    (∫ u : ℝ in Set.Ioi 0, c * Real.exp (-c * u) *
      Real.exp (-(E + d * u))) = c * Real.exp (-E) / (c + d) := by
  have heq : (fun u : ℝ => c * Real.exp (-c * u) * Real.exp (-(E + d * u))) =
      (fun u : ℝ => c * Real.exp (-(E + (c + d) * u))) := by
    funext u
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq]
  exact integral_affine_decay c E h

/-- The early history, with the actual finite and improper integrals. -/
theorem earlyHistory_closed (a h r x y : ℝ) {b t z : ℝ}
    (hbz : 0 < b + 2 * t * z) :
    earlyHistory a b h r t x y z =
      a * rootResponse b t z * Real.exp (-r * z * h) *
        laplaceWindow (a + r * (x + y - z)) h := by
  unfold earlyHistory
  have hinner (u : ℝ) :
      (∫ w : ℝ in Set.Ioi 0, b * Real.exp (-b * w) *
        Real.exp (-(r * (x + y) * u + r * z * (h - u) + 2 * t * z * w))) =
      b * Real.exp (-(r * (x + y) * u + r * z * (h - u))) /
        (b + 2 * t * z) := by
    exact integral_density_affine b (r * (x + y) * u + r * z * (h - u))
      (2 * t * z) hbz
  simp_rw [hinner]
  have heq :
      (fun u : ℝ => a * Real.exp (-a * u) *
        (b * Real.exp (-(r * (x + y) * u + r * z * (h - u))) /
          (b + 2 * t * z))) =
      (fun u : ℝ => (a * rootResponse b t z * Real.exp (-r * z * h)) *
        Real.exp (-(a + r * (x + y - z)) * u)) := by
    funext u
    have hexp : Real.exp (-a * u) *
        Real.exp (-(r * (x + y) * u + r * z * (h - u))) =
        Real.exp (-r * z * h) * Real.exp (-(a + r * (x + y - z)) * u) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      _ = a * (b / (b + 2 * t * z)) *
          (Real.exp (-a * u) * Real.exp (-(r * (x + y) * u + r * z * (h - u)))) := by ring
      _ = _ := by rw [hexp]; unfold rootResponse; ring
  rw [heq, intervalIntegral.integral_const_mul, integral_laplaceWindow]

/-- A designated above-root topology contributes one of three resolvents. -/
theorem lateHistory_closed {b t L z : ℝ}
    (hbz : 0 < b + 2 * t * z) (hroot : 0 < 3 * b + t * L) :
    lateHistory b t L z = (b / (3 * b + t * L)) * rootResponse b t z := by
  unfold lateHistory
  have hinner (u : ℝ) :
      (∫ w : ℝ in Set.Ioi 0, b * Real.exp (-b * w) *
        Real.exp (-(t * L * u + 2 * t * z * w))) =
      b * Real.exp (-(t * L * u)) / (b + 2 * t * z) := by
    exact integral_density_affine b (t * L * u) (2 * t * z) hbz
  simp_rw [hinner]
  have heq :
      (fun u : ℝ => b * Real.exp (-3 * b * u) *
        (b * Real.exp (-(t * L * u)) / (b + 2 * t * z))) =
      (fun u : ℝ => (b * rootResponse b t z) * Real.exp (-(3 * b + t * L) * u)) := by
    funext u
    have hexp : Real.exp (-3 * b * u) * Real.exp (-(t * L * u)) =
        Real.exp (-(3 * b + t * L) * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = (b * (b / (b + 2 * t * z))) *
          (Real.exp (-3 * b * u) * Real.exp (-(t * L * u))) := by ring
      _ = _ := by rw [hexp]; rfl
  rw [heq, integral_const_mul, integral_decay hroot]
  ring

end ReversibleTriples

end
