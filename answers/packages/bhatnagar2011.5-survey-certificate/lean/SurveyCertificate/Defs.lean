import Mathlib

open scoped Topology

set_option autoImplicit false

namespace SurveyCertificate

open scoped BigOperators

structure Prior (A : Type) [Fintype A] where
  weight : A → ℝ
  positive : ∀ a, 0 < weight a
  normalized : ∑ a : A, weight a = 1
  lower : ℝ
  lower_pos : 0 < lower
  lower_le : ∀ a, lower ≤ weight a

structure Experiment (A U : Type) [Fintype A] [Fintype U] (p : Prior A) where
  mass : U → ℝ
  belief : U → A → ℝ
  mass_nonneg : ∀ u, 0 ≤ mass u
  mass_sum : ∑ u : U, mass u = 1
  belief_nonneg : ∀ u a, 0 ≤ belief u a
  belief_sum : ∀ u, ∑ a : A, belief u a = 1
  consistent : ∀ a, ∑ u : U, mass u * belief u a = p.weight a

noncomputable def center {A : Type} [Fintype A] (p : Prior A) (w : A → ℝ) : A → ℝ :=
  fun a => w a / p.weight a - 1

noncomputable def weightedSquare {A : Type} [Fintype A] (p : Prior A) (u : A → ℝ) : ℝ :=
  ∑ a : A, p.weight a * (u a)^2

noncomputable def square {A : Type} [Fintype A]
    (H : Matrix A A ℝ) (u : A → ℝ) : ℝ :=
  ∑ a : A, ∑ b : A, u a * H a b * u b

def compatibleForm {A : Type} [Fintype A]
    (p : Prior A) (H : Matrix A A ℝ) (α β : ℝ) : Prop :=
  H.IsSymm ∧ 0 < α ∧ α ≤ β ∧
    ∀ u : A → ℝ, (∑ a : A, p.weight a * u a = 0) →
      α * weightedSquare p u ≤ square H u ∧ square H u ≤ β * weightedSquare p u

noncomputable def information {A U : Type} [Fintype A] [Fintype U] {p : Prior A}
    (H : Matrix A A ℝ) (E : Experiment A U p) : ℝ :=
  ∑ u : U, E.mass u * square H (center p (E.belief u))

noncomputable def chiInformation {A U : Type} [Fintype A] [Fintype U] {p : Prior A}
    (E : Experiment A U p) : ℝ :=
  ∑ u : U, E.mass u * weightedSquare p (center p (E.belief u))

noncomputable def jointDensity {A : Type} [Fintype A]
    (p : Prior A) (first second : A → ℝ) : ℝ :=
  ∑ a : A, first a * second a / p.weight a

noncomputable def jointBelief {A : Type} [Fintype A]
    (p : Prior A) (first second : A → ℝ) : A → ℝ :=
  if jointDensity p first second = 0 then p.weight
  else fun a => first a * second a / (p.weight a * jointDensity p first second)

noncomputable def jointInformation {A U V : Type} [Fintype A] [Fintype U] [Fintype V]
    {p : Prior A} (H : Matrix A A ℝ) (E : Experiment A U p) (J : Experiment A V p) : ℝ :=
  ∑ u : U, ∑ v : V, E.mass u * J.mass v * jointDensity p (E.belief u) (J.belief v) *
    square H (center p (jointBelief p (E.belief u) (J.belief v)))

noncomputable def jointChiInformation {A U V : Type} [Fintype A] [Fintype U] [Fintype V]
    {p : Prior A} (E : Experiment A U p) (J : Experiment A V p) : ℝ :=
  ∑ u : U, ∑ v : V, E.mass u * J.mass v * jointDensity p (E.belief u) (J.belief v) *
    weightedSquare p (center p (jointBelief p (E.belief u) (J.belief v)))

noncomputable def combineConstant (m α β : ℝ) : ℝ :=
  2 / α + β / (m * α^2) * (5 + 2 / m)

noncomputable def chiConstant (m : ℝ) : ℝ := 5 / m + 2 / m^2

def isSurvey {A U V : Type} [Fintype A] [Fintype U] [Fintype V]
    {p : Prior A} (E : Experiment A U p) (J : Experiment A V p) : Prop :=
  ∃ w : U → V → ℝ,
    (∀ u v, 0 ≤ w u v) ∧ (∀ u, ∑ v : V, w u v = E.mass u) ∧
      (∀ v, ∑ u : U, w u v = J.mass v) ∧
      ∀ u a, (∑ v : V, w u v * J.belief v a) = E.mass u * E.belief u a

structure Polynomial (T : Type) [Fintype T] where
  linear : T → T → ℝ
  higher : T → List (ℝ × List T)
  linear_nonneg : ∀ a b, 0 ≤ linear a b
  higher_nonneg : ∀ a term, term ∈ higher a → 0 ≤ term.1
  degree : ∀ a term, term ∈ higher a → 2 ≤ term.2.length

noncomputable def envelope {T : Type} [Fintype T] (P : Polynomial T)
    (x : T → ℝ) (a : T) : ℝ :=
  (∑ b : T, P.linear a b * x b) +
    ((P.higher a).map fun term => term.1 * (term.2.map x).prod).sum

structure Recipe (T : Type) where
  children : List T
  gain : Fin children.length → ℝ
  gain_nonneg : ∀ i, 0 ≤ gain i

noncomputable def overlap {k : ℕ} (C : ℝ) (y : Fin k → ℝ) : ℝ := by
  classical
  exact ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
    if 2 ≤ S.card then C^(S.card - 1) * ∏ i ∈ S, y i else 0

noncomputable def recipeEnvelope {T Ω : Type} [Fintype T] [Fintype Ω]
    (C : T → ℝ) (B : T → T → ℝ) (mass : T → Ω → ℝ)
    (recipe : T → Ω → Recipe T) (x : T → ℝ) (a : T) : ℝ :=
  (∑ b : T, B a b * x b) +
    ∑ ω : Ω, mass a ω * overlap (C a) (fun i =>
      (recipe a ω).gain i * x ((recipe a ω).children.get i))

abbrev ExampleGrid := Fin 9

noncomputable def gridPosition (i : ExampleGrid) : ℝ := (i.val : ℝ) / 8

noncomputable def exampleStart (i : ExampleGrid) : ℝ :=
  if i.val = 0 then 2 / 3 else if i.val = 8 then 1 / 3 else 0

noncomputable def exampleGridUpdate (law : ExampleGrid → ℝ) (i : ExampleGrid) : ℝ :=
  ∑ j : ExampleGrid, ∑ k : ExampleGrid,
    let θ : ℝ := 13 / 25
    let p : ℝ := 1 / 3
    let a := (1 + θ * (gridPosition j / p - 1)) *
      (1 + θ * (gridPosition k / p - 1))
    let b := (1 + θ * ((1 - gridPosition j) / (1 - p) - 1)) *
      (1 + θ * ((1 - gridPosition k) / (1 - p) - 1))
    let z := p * a + (1 - p) * b
    let post := p * a / z
    law j * law k * z * max 0 (1 - |8*post - (i.val : ℝ)|)

noncomputable def exampleSurvey : ℕ → ExampleGrid → ℝ
  | 0 => exampleStart
  | n + 1 => exampleGridUpdate (exampleSurvey n)

noncomputable def exampleInfo (n : ℕ) : ℝ :=
  ∑ i : ExampleGrid, exampleSurvey n i * (gridPosition i - (1/3 : ℝ))^2 /
    ((1/3 : ℝ) * (2/3 : ℝ))

noncomputable def examplePolynomial (x : ℝ) : ℝ :=
  2 * (13 / 25 : ℝ)^2 * x + 33 * (13 / 25 : ℝ)^4 * x^2

end SurveyCertificate
