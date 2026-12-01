import Mathlib

/-! Definitions shared verbatim with the independent Palomar Challenge. -/
namespace CollisionRegularization
open scoped BigOperators

def IsLaw {A : Type*} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def IsKernel {A B : Type*} [Fintype A] [Fintype B] (K : A → B → ℝ) : Prop :=
  (∀ a b, 0 ≤ K a b) ∧ ∀ a, ∑ b, K a b = 1

noncomputable def push {A B : Type*} [Fintype A] (K : A → B → ℝ)
    (p : A → ℝ) (b : B) : ℝ := ∑ a, p a * K a b

noncomputable def h2 {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ :=
  ∑ a, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2

noncomputable def hellinger {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ :=
  Real.sqrt (h2 p q)

abbrev Character (n : ℕ) := Fin n → Bool

noncomputable def bitAmplitude (s : ℝ) (a b : Bool) : ℝ :=
  if a = b then Real.cos s else Real.sin s

noncomputable def noiseAmplitude (n : ℕ) (s : ℝ) (x y : Character n) : ℝ :=
  ∏ i, bitAmplitude s (x i) (y i)

noncomputable def noiseKernel (n : ℕ) (s : ℝ) (x y : Character n) : ℝ :=
  noiseAmplitude n s x y ^ 2

noncomputable def regularize (n : ℕ) (s : ℝ) (p : Character n → ℝ) : Character n → ℝ :=
  push (noiseKernel n s) p

def bitKernel (u : ℝ) (a b : Bool) : ℝ := if a = b then 1 - u else u

def terminalKernel (n : ℕ) (u : Fin n → ℝ) (x y : Character n) : ℝ :=
  ∏ i, bitKernel (u i) (x i) (y i)

noncomputable def leafLaw (n : ℕ) (u : Fin n → ℝ)
    (core : Character n → ℝ) : Character n → ℝ := push (terminalKernel n u) core

def composeRate (u v : ℝ) : ℝ := u + v - 2 * u * v

def ValidRates (n : ℕ) (u : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ u i ∧ u i ≤ 1 / 2

/-- The ordinary terminal-edge parametrization, with the internal joint law
    ranging over the explicitly supplied class C. There is no closure axiom. -/
def LeafModel (n : ℕ) (C : Set (Character n → ℝ)) (p : Character n → ℝ) : Prop :=
  ∃ core ∈ C, ∃ u : Fin n → ℝ, ValidRates n u ∧ p = leafLaw n u core

def Angle (s : ℝ) : Prop := 0 ≤ s ∧ s ≤ Real.pi / 4

/-- A length upper bound, expressed using every finite ordered partition.
    Extending a finite partition constantly shows equivalence with the usual
    supremum-of-polygonal-sums definition of metric length. -/
def Budget {A : Type*} [Fintype A] (γ : ℝ → A → ℝ) (L : ℝ) : Prop :=
  ∀ (m : ℕ) (t : ℕ → ℝ), Monotone t →
    (∀ i, 0 ≤ t i ∧ t i ≤ 1) →
    ∑ i ∈ Finset.range m, hellinger (γ (t i)) (γ (t (i + 1))) ≤ L

noncomputable def leftBridge (n : ℕ) (s : ℝ) (p : Character n → ℝ)
    (t : ℝ) : Character n → ℝ := regularize n (s * t) p

noncomputable def rightBridge (n : ℕ) (s : ℝ) (p : Character n → ℝ)
    (t : ℝ) : Character n → ℝ := regularize n (s * (1 - t)) p

noncomputable def middlePath (n : ℕ) (s : ℝ) (γ : ℝ → Character n → ℝ)
    (t : ℝ) : Character n → ℝ := regularize n s (γ t)

/-- A finite chain of three paths with explicit matching endpoints and budgets.
    No shortest path, existence theorem, or metric equality is a field. -/
def ThreePieceCertificate (n : ℕ) (p q : Character n → ℝ)
    (a b c : ℝ → Character n → ℝ) (A B C : ℝ) : Prop :=
  a 0 = p ∧ a 1 = b 0 ∧ b 1 = c 0 ∧ c 1 = q ∧
  Budget a A ∧ Budget b B ∧ Budget c C

end CollisionRegularization
