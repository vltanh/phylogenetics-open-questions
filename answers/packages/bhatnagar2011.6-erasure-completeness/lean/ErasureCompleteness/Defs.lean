import Mathlib

set_option autoImplicit false

namespace ErasureCompleteness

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

noncomputable def cutsetProduct {A I X Y : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (top : X → (I → A) → ℝ)
    (experiments : I → A → Y → ℝ) (x : X) (z : I → Y) : ℝ :=
  ∑ states : I → A, top x states * ∏ i : I, experiments i (states i) (z i)

noncomputable def gridError (d h : ℕ) (stepError : ℝ) : ℝ :=
  stepError * ∑ j ∈ Finset.range h, (d : ℝ)^j

abbrev BinaryGrid := Fin 7

def gridPosition (R : Type) [DivisionRing R] (i : BinaryGrid) : R :=
  (i.val : R) / 6

def exampleLeaf (R : Type) [DivisionRing R] (i : BinaryGrid) : R :=
  if i.val = 0 then 1 / 3 else if i.val = 6 then 2 / 3 else 0

def exampleStep (R : Type) [DivisionRing R] [LinearOrder R]
    (weights : BinaryGrid → R) (i : BinaryGrid) : R :=
  ∑ j : BinaryGrid, ∑ k : BinaryGrid,
    let root₀ := (3 / 2 - (3 / 4 : R) * gridPosition R j) *
      (3 / 2 - (3 / 4 : R) * gridPosition R k)
    let root₁ := ((3 / 2 : R) * gridPosition R j) * ((3 / 2 : R) * gridPosition R k)
    let z := (2 / 3 : R) * root₀ + (1 / 3 : R) * root₁
    let p := (2 / 3 : R) * root₀ / z
    weights j * weights k * z * max 0 (1 - |6*p - (i.val : R)|)

noncomputable def exampleSurvey : ℕ → BinaryGrid → ℝ
  | 0 => exampleLeaf ℝ
  | h + 1 => exampleStep ℝ (exampleSurvey h)

def gridRetention (R : Type) [DivisionRing R] [LinearOrder R] (weights : BinaryGrid → R) : R :=
  ∑ i : BinaryGrid, weights i *
    (1 - min (gridPosition R i / (2/3 : R)) ((1-gridPosition R i) / (1/3 : R)))

noncomputable def exampleRetention (h : ℕ) : ℝ := gridRetention ℝ (exampleSurvey h)

noncomputable def examplePolynomial (x : ℝ) : ℝ :=
  x / 2 + (33 / 16 : ℝ) * x^2

end ErasureCompleteness
