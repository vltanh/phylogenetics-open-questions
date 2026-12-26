import CfnCritical.Defs

noncomputable section

set_option autoImplicit false

namespace CfnCriticalChallenge

open CfnCritical

theorem mixture_moments (C x a : ℝ) :
    let P := mixture C x a
    let A := energy C - dispersion x
    let B := energy C + dispersion x
    let t := 1 - 2 * a
    moment P 0 1 = A ∧ moment P 2 3 = A ∧
      moment P 0 2 = t * A ∧ moment P 1 3 = t * A ∧
      moment P 0 3 = t * B ∧ moment P 1 2 = t * B ∧ fourthMoment P = A^2 := by
  sorry

theorem third_invariant (p : Leaf → ℝ) (t : ℝ) :
    let Q := model .t3 p t
    moment Q 0 1 * moment Q 2 3 = moment Q 0 2 * moment Q 1 3 := by
  sorry

theorem swap_equality (C x : ℝ) (hr : rate C x) :
    difference C x (criticalAlpha C x) = 0 := by
  sorry

theorem outside_star_scale (C : ℝ) (hC : 0 < C ∧ C < 1 / 2) :
    ∃ M x₀ : ℝ, 0 < M ∧ 0 < x₀ ∧ ∀ x a : ℝ,
      rate C x → x < x₀ → M * dispersion x ≤ a → a ≤ 1 / 2 →
        0 < difference C x a := by
  sorry

theorem normal_profile_sign (v d o beta : ℝ)
    (hv : 0 < v) (hd : 0 < d + o) (ho : o < 0) (hbeta : 0 ≤ beta) :
    (profile v d o beta < 0 ↔ beta < 1 / v) ∧
      (profile v d o beta = 0 ↔ beta = 1 / v) ∧
      (0 < profile v d o beta ↔ 1 / v < beta) := by
  sorry

theorem bounded_profile_error (C M : ℝ) (hC : 0 < C ∧ C < 1 / 2) (hM : 0 < M) :
    ∃ K x₀ : ℝ, 0 ≤ K ∧ 0 < x₀ ∧ ∀ x beta : ℝ,
      rate C x → x < x₀ → 0 ≤ beta → beta ≤ M →
      let z := dispersion x
      let v := energy C
      |difference C x (beta * z) - z^2 * profile v (diagonal v) (offDiagonal v) beta| ≤
        K * z^3 := by
  sorry

theorem local_profile_increasing (C : ℝ) (hC : 0 < C ∧ C < 1 / 2) :
    ∃ width x₀ : ℝ, 0 < width ∧ 0 < x₀ ∧ ∀ x : ℝ,
      rate C x → x < x₀ →
      StrictMonoOn (fun beta => difference C x (beta * dispersion x))
        (Set.Icc (1 / energy C - width) (1 / energy C + width)) := by
  sorry

theorem unique_crossing (C : ℝ) (hC : 0 < C ∧ C < 1 / 2) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x a : ℝ, rate C x → x < x₀ → 0 ≤ a → a ≤ 1 / 2 →
      (difference C x a < 0 ↔ a < criticalAlpha C x) ∧
        (difference C x a = 0 ↔ a = criticalAlpha C x) ∧
        (0 < difference C x a ↔ criticalAlpha C x < a) := by
  sorry

end CfnCriticalChallenge
