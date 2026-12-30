module

public import Mathlib

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

/-! ### Finite inheritance process -/

variable {S : Type*} [Fintype S]

def mean (w f : S → ℝ) : ℝ := ∑ x, w x * f x

def centered (C : S → Bool) (p : ℝ) (x : S) : ℝ :=
  (if C x then 1 else 0) - p

/-- Negative spatial generator, allowing events with no change. -/
def lap (q : S → S → ℝ) (f : S → ℝ) (x : S) : ℝ :=
  ∑ y, q x y * (f x - f y)

def reversible (π : S → ℝ) (q : S → S → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ (∀ x y, 0 ≤ q x y) ∧
    ∀ x y, π x * q x y = π y * q y x

def escape (q : S → S → ℝ) (C : S → Bool) : Prop :=
  ∀ x, ∃ y, C y = false ∧ Relation.ReflTransGen (fun u v => 0 < q u v) x y

/-- Shift z, interior source r and exterior value r. -/
def killed (q : S → S → ℝ) (C : S → Bool) (z : ℝ) (r f : S → ℝ) : Prop :=
  ∀ x, (if C x then lap q f x + z * f x else f x) = r x

def energy (π : S → ℝ) (q : S → S → ℝ) (f g : S → ℝ) : ℝ :=
  ∑ x, π x * f x * lap q g x

def neutralCov (π : S → ℝ) (C : S → Bool) (p : ℝ) (g : ℝ → S → ℝ)
    (t : ℝ) : ℝ := ∑ x, π x * centered C p x * g t x

/-! ### Independent rows resetting at unit rate -/

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

def productLaw (w : I → A → ℝ) (x : I → A) : ℝ := ∏ i, w i (x i)

def resetProb (w : I → A → ℝ) (t : ℝ) (x y : I → A) (i : I) : ℝ :=
  (if x i = y i then Real.exp (-t) else 0) + (1-Real.exp (-t)) * w i (y i)

def reset (w : I → A → ℝ) (t : ℝ) (x y : I → A) : ℝ :=
  ∏ i, resetProb w t x y i

def jump (w : I → A → ℝ) (x y : I → A) : ℝ :=
  ∑ i, ∑ a, if Function.update x i a = y then w i a else 0

def future (w : I → A → ℝ) (f : (I → A) → ℝ) (t : ℝ) (x : I → A) : ℝ :=
  ∑ y, reset w t x y * f y

/-- The factor of the product expansion indexed by a subset of rows. -/
def component (w : I → A → ℝ) (J : Finset I) (y : I → A) (i : I) (a : A) : ℝ :=
  if i ∈ J then (if a = y i then 1 else 0) - w i (y i) else w i (y i)

def atom (w : I → A → ℝ) (J : Finset I) (y x : I → A) : ℝ :=
  ∏ i, component w J y i (x i)

def level (w : I → A → ℝ) (f : (I → A) → ℝ) (J : Finset I) (x : I → A) : ℝ :=
  ∑ y, atom w J y x * f y

def potential (w : I → A → ℝ) (f : (I → A) → ℝ) (x : I → A) : ℝ :=
  ∑ J : Finset I, (J.card : ℝ)⁻¹ * level w f J x

end SweepTracts
