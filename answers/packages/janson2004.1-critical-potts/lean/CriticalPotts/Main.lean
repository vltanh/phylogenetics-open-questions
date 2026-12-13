import CriticalPotts.Core

/-! Statements of the manuscript results. Proof development is deferred. -/

noncomputable section

open scoped BigOperators

namespace CriticalPotts

/-- Lemma 2, including the common-variance bound for heterogeneous experiments. -/
theorem quadratic_estimate {B q : ℕ} {«λ» : ℝ} (h : IsCritical B q «λ») :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Y : Fin B → Type) [(j : Fin B) → Fintype (Y j)]
        (children : (j : Fin B) → Channel q (Y j)) (x Y₄ : ℝ),
        (∀ j, IsChannel (children j) ∧ IsSymmetric (children j)) →
        (∀ j, moment (children j) 1 = x ∧ moment (children j) 2 ≤ Y₄) →
        let x' := moment (combine «λ» children) 1
        let y₄' := moment (combine «λ» children) 2
        |x' - (B : ℝ) * «λ»^2 * x| ≤ C * x^2 ∧
        |x' - (B : ℝ) * «λ»^2 * x
            - (B.choose 2 : ℝ) * «λ»^4 * ((q : ℝ) - 4) / ((q : ℝ) - 1) * x^2| ≤
          C * (x * Real.sqrt (x * Y₄) + x^3) ∧
        y₄' ≤ (B : ℝ) * «λ»^4 * Y₄ + C * x^2 := by
  sorry

/-- Lemma 3, burn-in and fourth-moment propagation for finite experiments. -/
theorem fourth_moment_control {B q : ℕ} {«λ» : ℝ} (h : IsCritical B q «λ») :
    ∃ K₄ η L : ℝ, 0 < K₄ ∧ 0 < η ∧ η ≤ 1 ∧ 0 < L ∧
      ∀ (Y : Type) [Fintype Y] (E : Channel q Y),
        IsChannel E → IsSymmetric E →
        let x := fun n => moment (levelChannel B «λ» E n) 1
        0 < x 0 → x 0 ≤ η →
        ∃ T : ℕ, (T : ℝ) ≤ L * (1 + Real.log (1 / x 0)) ∧
          (∀ t ≤ T, x 0 / 2 ≤ x t ∧ x t ≤ 2 * x 0) ∧
          (∀ n ≥ T, moment (levelChannel B «λ» E n) 2 ≤ K₄ * x n ^ 2) := by
  sorry

/-- Lemma 3, simultaneous fourth, sixth and signed third moments in four states. -/
theorem four_state_moment_control {B : ℕ} {«λ» : ℝ} (h : IsCritical B 4 «λ») :
    ∃ K₄ K₆ Kₘ η L : ℝ,
      0 < K₄ ∧ 0 < K₆ ∧ 0 < Kₘ ∧ 0 < η ∧ η ≤ 1 ∧ 0 < L ∧
      ∀ (Y : Type) [Fintype Y] (E : Channel 4 Y),
        IsChannel E → IsSymmetric E →
        let x := fun n => moment (levelChannel B «λ» E n) 1
        0 < x 0 → x 0 ≤ η →
        ∃ T : ℕ, (T : ℝ) ≤ L * (1 + Real.log (1 / x 0)) ∧
          (∀ t ≤ T, x 0 / 2 ≤ x t ∧ x t ≤ 2 * x 0) ∧
          (∀ n ≥ T, moment (levelChannel B «λ» E n) 2 ≤ K₄ * x n ^ 2 ∧
            moment (levelChannel B «λ» E n) 3 ≤ K₆ * x n ^ 3 ∧
            |signedThird (levelChannel B «λ» E n)| ≤ Kₘ * x n ^ 2) := by
  sorry

/-- Section 4, the corrected cubic drift with uniform error. -/
theorem four_state_cubic_drift {B : ℕ} {«λ» K₄ K₆ Kₘ : ℝ}
    (h : IsCritical B 4 «λ») (h₄ : 0 < K₄) (h₆ : 0 < K₆) (hₘ : 0 < Kₘ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Y : Type) [Fintype Y] (E : Channel 4 Y),
        IsChannel E → IsSymmetric E →
        let E' := combine (Y := fun _ : Fin B => Y) «λ» (fun _ => E)
        let x := moment E 1
        let x' := moment E' 1
        let A := moment E 2 / 3
        let A' := moment E' 2 / 3
        let m := signedThird E
        let m' := signedThird E'
        0 ≤ x → x ≤ 1 → moment E 2 ≤ K₄ * x^2 → moment E 3 ≤ K₆ * x^3 →
        |m| ≤ Kₘ * x^2 →
        |potential B «λ» x' A' m' - potential B «λ» x A m +
          2 * (B.choose 2 : ℝ) * «λ»^6 * (7 * ((B : ℝ) + 1) + 36 / «λ») * (x / 3)^3| ≤
            C * x^3 * Real.sqrt x := by
  sorry

/-- Theorem 1, all three robust observation conventions. -/
theorem critical_potts_classification {B q : ℕ} {«λ» : ℝ} (h : IsCritical B q «λ») :
    (PositiveCase B q «λ» → PositiveOutcome B q «λ») ∧
      (¬ PositiveCase B q «λ» → NegativeOutcome B q «λ») := by
  sorry

end CriticalPotts
