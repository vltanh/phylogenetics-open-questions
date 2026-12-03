import Mathlib

set_option autoImplicit false

namespace ErasureCompletenessChallenge

open scoped BigOperators

def stochastic {A Y : Type} [Fintype Y] (W : A → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ W x y) ∧ ∀ x, ∑ y : Y, W x y = 1

noncomputable def composition {A Y Z : Type} [Fintype Y]
    (U : A → Y → ℝ) (K : Y → Z → ℝ) (x : A) (z : Z) : ℝ :=
  ∑ y : Y, U x y * K y z

def degraded {A Y Z : Type} [Fintype Y] [Fintype Z]
    (W : A → Z → ℝ) (U : A → Y → ℝ) : Prop :=
  ∃ K : Y → Z → ℝ, stochastic K ∧ ∀ x z, W x z = composition U K x z

noncomputable def erase {A : Type} (s : ℝ) (x : A) (output : Option A) : ℝ := by
  classical
  exact match output with
  | none => 1 - s
  | some y => if x = y then s else 0

noncomputable def commonMass {A Y : Type} [Fintype A] [Nonempty A]
    (W : A → Y → ℝ) (y : Y) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun x => W x y)

noncomputable def retention {A Y : Type} [Fintype A] [Nonempty A] [Fintype Y]
    (W : A → Y → ℝ) : ℝ :=
  1 - ∑ y : Y, commonMass W y

noncomputable def tv {Y : Type} [Fintype Y] (p q : Y → ℝ) : ℝ :=
  (∑ y : Y, |p y - q y|) / 2

noncomputable def observationMass {A Y : Type} [Fintype A]
    (prior : A → ℝ) (W : A → Y → ℝ) (y : Y) : ℝ :=
  ∑ x : A, prior x * W x y

noncomputable def posterior {A Y : Type} [Fintype A]
    (prior : A → ℝ) (W : A → Y → ℝ) (y : Y) (x : A) : ℝ :=
  if observationMass prior W y = 0 then prior x
  else prior x * W x y / observationMass prior W y

noncomputable def posteriorCost {A : Type} [Fintype A] [Nonempty A]
    (prior p : A → ℝ) : ℝ :=
  1 - Finset.univ.inf' Finset.univ_nonempty (fun x => p x / prior x)

noncomputable def cutsetProduct {A I X Y : Type} [Fintype I] [Fintype A]
    (top : X → (I → A) → ℝ)
    (experiments : I → A → Y → ℝ) (x : X) (z : I → Y) : ℝ :=
  ∑ states : I → A, top x states * ∏ i : I, experiments i (states i) (z i)

noncomputable def gridError (d h : ℕ) (stepError : ℝ) : ℝ :=
  stepError * ∑ j ∈ Finset.range h, (d : ℝ)^j

abbrev BinaryGrid := Fin 7

noncomputable def gridPosition (i : BinaryGrid) : ℝ := (i.val : ℝ) / 6

noncomputable def exampleLeaf (i : BinaryGrid) : ℝ :=
  if i.val = 0 then 1 / 3 else if i.val = 6 then 2 / 3 else 0

noncomputable def exampleStep (weights : BinaryGrid → ℝ) (i : BinaryGrid) : ℝ :=
  ∑ j : BinaryGrid, ∑ k : BinaryGrid,
    let root₀ := (3 / 2 - (3 / 4 : ℝ) * gridPosition j) *
      (3 / 2 - (3 / 4 : ℝ) * gridPosition k)
    let root₁ := ((3 / 2 : ℝ) * gridPosition j) * ((3 / 2 : ℝ) * gridPosition k)
    let z := (2 / 3 : ℝ) * root₀ + (1 / 3 : ℝ) * root₁
    let p := (2 / 3 : ℝ) * root₀ / z
    weights j * weights k * z * max 0 (1 - |6*p - (i.val : ℝ)|)

noncomputable def exampleSurvey : ℕ → BinaryGrid → ℝ
  | 0 => exampleLeaf
  | h + 1 => exampleStep (exampleSurvey h)

noncomputable def exampleRetention (h : ℕ) : ℝ :=
  ∑ i : BinaryGrid, exampleSurvey h i *
    (1 - min (gridPosition i / (2/3 : ℝ)) ((1-gridPosition i) / (1/3 : ℝ)))

noncomputable def examplePolynomial (x : ℝ) : ℝ :=
  x / 2 + (33 / 16 : ℝ) * x^2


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
