module

public import Mathlib

@[expose] public noncomputable section

open scoped BigOperators
namespace FastQuartetCharges

local instance (p : Prop) : Decidable p := Classical.propDecidable p

inductive Side where
  | left
  | right
  | outside
  deriving DecidableEq, Fintype

def indic (p : Prop) : ℤ := if p then 1 else 0

def charged (a b c d : Side) : ℤ :=
  indic ((a = .left ∧ b = .left ∧ c = .right ∧ (d = .right ∨ d = .outside)) ∨
    (a = .left ∧ b = .left ∧ c = .outside ∧ d = .right) ∨
    (c = .left ∧ d = .left ∧ a = .right ∧ (b = .right ∨ b = .outside)) ∨
    (c = .left ∧ d = .left ∧ a = .outside ∧ b = .right) ∨
    (a = .right ∧ b = .right ∧ c = .left ∧ (d = .left ∨ d = .outside)) ∨
    (a = .right ∧ b = .right ∧ c = .outside ∧ d = .left) ∨
    (c = .right ∧ d = .right ∧ a = .left ∧ (b = .left ∨ b = .outside)) ∨
    (c = .right ∧ d = .right ∧ a = .outside ∧ b = .left))

def polynomial (a b c d : Side) : ℤ :=
  let l : Side → ℤ := fun x => indic (x = .left)
  let r : Side → ℤ := fun x => indic (x = .right)
  l a * l b * (r c + r d) + r a * r b * (l c + l d) +
    l c * l d * (r a + r b) + r c * r d * (l a + l b) -
    (l a * l b * l c * r d + l a * l b * r c * l d +
      l a * r b * l c * l d + r a * l b * l c * l d +
      r a * r b * r c * l d + r a * r b * l c * r d +
      r a * l b * r c * r d + l a * r b * r c * r d) -
    3 * (l a * l b * r c * r d + r a * r b * l c * l d)

inductive Choice (n : ℕ) where
  | absent
  | leaf : Fin n → Bool → Choice n
  | branch : Fin (n - 1) → Bool → Bool → Choice n
  deriving DecidableEq, Fintype

def Choice.leftEmpty {n : ℕ} : Choice n → Bool
  | .absent => true
  | .leaf _ forward => ! forward
  | .branch _ split forward => ! split && ! forward

def Choice.rightEmpty {n : ℕ} : Choice n → Bool
  | .absent => true
  | .leaf _ forward => forward
  | .branch _ split forward => ! split && forward

def Choice.primary {n : ℕ} : Choice n → Bool
  | .absent => false
  | .leaf _ forward => forward
  | .branch _ _ forward => forward

def Choice.present {n : ℕ} : Choice n → Bool
  | .absent => false
  | _ => true

def Valid {t : ℕ} {n : Fin t → ℕ} (C : (i : Fin t) → Choice (n i)) : Prop :=
  (∃ i, (C i).leftEmpty = false) ∧ ∃ i, (C i).rightEmpty = false

def Canonical {t : ℕ} {n : Fin t → ℕ} (C : (i : Fin t) → Choice (n i)) : Prop :=
  ∃ i, (C i).primary = true ∧ ∀ j < i, (C j).present = false

def rectangle {α β : Type*} (A : Finset α) (B : Finset β) (w : α → β → ℤ) : ℤ :=
  ∑ a ∈ A, ∑ b ∈ B, w a b

end FastQuartetCharges
