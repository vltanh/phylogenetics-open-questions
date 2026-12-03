import ErasureCompleteness.Defs

set_option autoImplicit false

namespace ErasureCompletenessChallenge

open ErasureCompleteness

open Filter
open scoped BigOperators

theorem exact_erasure_retention {A Y : Type} [Fintype A] [Nonempty A] [Fintype Y]
    (W : A → Y → ℝ) (hW : stochastic W) (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) :
    degraded W (erase s) ↔ retention W ≤ s := by
  sorry

theorem posterior_retention {A Y : Type} [Fintype A] [Nonempty A] [Fintype Y]
    (prior : A → ℝ) (hprior : ∀ x, 0 < prior x) (hsum : ∑ x : A, prior x = 1)
    (W : A → Y → ℝ) (hW : stochastic W) :
    retention W = ∑ y : Y, observationMass prior W y * posteriorCost prior (posterior prior W y) := by
  sorry

theorem survey_retention_bound {A Y Z : Type} [Fintype A] [Nonempty A]
    [Fintype Y] [Fintype Z] (prior : A → ℝ) (hp : ∀ a, 0 < prior a)
    (hps : ∑ a : A, prior a = 1)
    (W : A → Y → ℝ) (T : A → Z → ℝ) (hW : stochastic W) (hT : stochastic T)
    (γ : Y → Z → ℝ) (hγ : ∀ y z, 0 ≤ γ y z)
    (hrows : ∀ y, ∑ z : Z, γ y z = observationMass prior W y)
    (hcols : ∀ z, ∑ y : Y, γ y z = observationMass prior T z)
    (hbary : ∀ y a, (∑ z : Z, γ y z * posterior prior T z a) =
      observationMass prior W y * posterior prior W y a) :
    retention W ≤ retention T := by
  sorry

theorem independent_cutset_garbling {A I X Y : Type} [Fintype A] [Nonempty A]
    [Fintype I] [Fintype Y]
    (top : X → (I → A) → ℝ) (htop : stochastic top)
    (W : I → A → Y → ℝ) (hW : ∀ i, stochastic (W i))
    (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) (hsmall : ∀ i, retention (W i) ≤ s) :
    degraded (cutsetProduct top W) (cutsetProduct top (fun _ => erase s)) := by
  sorry

theorem grid_step_garbling_error {A Y Z : Type} [Fintype A]
    [Fintype Y] [Fintype Z] (prior : A → ℝ) (m η : ℝ)
    (hm : 0 < m) (hprior : ∀ a, m ≤ prior a) (hps : ∑ a : A, prior a = 1)
    (W : A → Y → ℝ) (T : A → Z → ℝ) (hW : stochastic W) (hT : stochastic T)
    (γ : Y → Z → ℝ) (hγ : ∀ y z, 0 ≤ γ y z)
    (hrows : ∀ y, ∑ z : Z, γ y z = observationMass prior W y)
    (hcols : ∀ z, ∑ y : Y, γ y z = observationMass prior T z)
    (hclose : ∀ y z a, 0 < γ y z →
      |posterior prior W y a - posterior prior T z a| ≤ η) (hη : 0 ≤ η) :
    ∃ K : Y → Z → ℝ, stochastic K ∧
      ∀ a, tv (T a) (composition W K a) ≤ η / (2 * m) := by
  sorry

theorem retention_row_error {A Y Z : Type} [Fintype A] [Nonempty A]
    [Fintype Y] [Fintype Z] (W : A → Y → ℝ) (T : A → Z → ℝ)
    (hW : stochastic W) (hT : stochastic T) (K : Y → Z → ℝ) (hK : stochastic K)
    (e : ℝ) (hrow : ∀ a, tv (T a) (composition W K a) ≤ e) :
    retention T ≤ retention W + (Fintype.card A : ℝ) * e := by
  sorry

theorem finite_resolution_certificate {A : Type} [Fintype A] [Nonempty A]
    (d : ℕ) (hd : 2 ≤ d) (m s : ℝ) (hm : 0 < m) (hs : 0 < s)
    (actual : ℕ → ℝ) (estimate : ℕ → ℕ → ℝ)
    (hzero : Tendsto actual atTop (𝓝 0))
    (hbound : ∀ h M : ℕ, 0 < M →
      actual h ≤ estimate h M ∧
      estimate h M ≤ actual h + (Fintype.card A : ℝ) *
        gridError d h (1 / (2*m*(M : ℝ)))) :
    ∃ h M : ℕ, 0 < M ∧ estimate h M < s := by
  sorry

theorem zero_entry_example :
    exampleRetention 5 < 17/100 ∧
    examplePolynomial (1/5) = (73/80 : ℝ) * (1/5) := by
  sorry

end ErasureCompletenessChallenge
