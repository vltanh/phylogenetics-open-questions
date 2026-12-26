module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace SingletCodon

noncomputable section

abbrev Triplet (A : Type*) := Fin 3 → A

def Probability {A : Type*} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def Stochastic {A : Type*} [Fintype A] (k : A → A → ℝ) : Prop :=
  ∀ a, Probability (k a)

def indicator (condition : Prop) : ℝ := by
  classical
  exact if condition then 1 else 0

variable {A : Type*} [Fintype A] [DecidableEq A]

def exchangeRate {L : Type*} [DecidableEq L]
    (pi : Triplet A → ℝ) (exchange : Triplet A → Triplet A → ℝ)
    (label : Triplet A → L) (omega : ℝ) (x y : Triplet A) : ℝ :=
  if (Finset.univ.filter fun i => x i ≠ y i).card = 1 then
    exchange x y * pi y * (if label x = label y then 1 else omega)
  else 0

def generator {L : Type*} [DecidableEq L]
    (pi : Triplet A → ℝ) (exchange : Triplet A → Triplet A → ℝ)
    (label : Triplet A → L) (omega : ℝ) (x y : Triplet A) : ℝ :=
  if x = y then -∑ z, exchangeRate pi exchange label omega x z
  else exchangeRate pi exchange label omega x y

/-- Triplets are numbered in parent-before-child order. Each real match names
the branch proposal and its parental coordinate. None indicates a fresh or
virtual position when the row is not at the root. -/
structure Pattern (n : ℕ) (P : Type*) where
  root : Fin n → Bool
  source : P → Fin n
  supplier : Fin n → Fin 3 → Option (P × Fin 3)
  earlier : ∀ t i p j, supplier t i = some (p, j) → source p < t

def positionFactor {n : ℕ} {P : Type*}
    (s : Pattern n P) (h : Fin n → Fin 3 → A → ℝ)
    (x : Fin n → Triplet A) (z : P → Triplet A)
    (t : Fin n) (i : Fin 3) : ℝ :=
  match s.supplier t i with
  | none => h t i (x t i)
  | some (p, j) => indicator (z p j = x t i)

def jointWeight {n : ℕ} {P : Type*} [Fintype P]
    (s : Pattern n P) (pi : Triplet A → ℝ) (k : P → Triplet A → Triplet A → ℝ)
    (h : Fin n → Fin 3 → A → ℝ) (x : Fin n → Triplet A) (z : P → Triplet A) : ℝ :=
  (∏ t, if s.root t then pi (x t)
    else ∏ i, positionFactor s h x z t i) *
  ∏ p, k p (x (s.source p)) (z p)

def observedMass {n : ℕ} {P O : Type*} [Fintype P] [DecidableEq P] [Fintype O]
    (s : Pattern n P) (pi : Triplet A → ℝ) (k : P → Triplet A → Triplet A → ℝ)
    (h : Fin n → Fin 3 → A → ℝ) (keep : (Fin n → Triplet A) → Prop)
    (read : O → Fin n × Fin 3) (y : O → A) : ℝ :=
  ∑ x : Fin n → Triplet A, ∑ z : P → Triplet A,
    jointWeight s pi k h x z * indicator (keep x) *
    indicator ((fun o => x (read o).1 (read o).2) = y)

def supportMass {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (s : Pattern n P) (pi : Triplet A → ℝ) (k : P → Triplet A → Triplet A → ℝ)
    (h : Fin n → Fin 3 → A → ℝ) (keep : (Fin n → Triplet A) → Prop) : ℝ :=
  ∑ x : Fin n → Triplet A, ∑ z : P → Triplet A,
    jointWeight s pi k h x z * indicator (keep x)

/-- A proposal may transmit an arbitrary subset of its coordinates. -/
def transmission (k : Triplet A → Triplet A → ℝ)
    (x y : Triplet A) (retained : Finset (Fin 3)) : ℝ :=
  ∑ z, k x z * ∏ i ∈ retained, indicator (z i = y i)

def binaryLaw (x : Triplet (Fin 2)) : ℝ :=
  if x 0 = x 2 then 4 / 20 else 1 / 20

end

end SingletCodon
