module
public import Mathlib
public section

namespace ModeLoss
open scoped BigOperators

@[expose] def Probability {Y : Type*} [Fintype Y] (p : Y → ℝ) : Prop :=
  (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1

@[expose] def Mode {Y : Type*} (p : Y → ℝ) (i : Y) : Prop := ∀ y, p y ≤ p i

@[expose] noncomputable def risk {A Y : Type*} [Fintype Y]
    (L : A → Y → ℝ) (p : Y → ℝ) (a : A) : ℝ := ∑ y, p y * L a y

@[expose] def Preserves {Y U : Type*} [Fintype Y] (L : Sum Y U → Y → ℝ) : Prop :=
  ∀ p, Probability p → ∀ i, Mode p i → ∀ a, risk L p (.inl i) ≤ risk L p a

@[expose] def BlockBudget {Y U : Type*} [Fintype Y] [DecidableEq Y]
    (L : Sum Y U → Y → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧
    (∀ i y, L (.inl i) y = L (.inl y) y + (if i = y then 0 else c)) ∧
    (∀ u, (∑ y, max 0 (c + L (.inl y) y - L (.inr u) y)) ≤ c)

end ModeLoss
