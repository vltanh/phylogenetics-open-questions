module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
@[expose] public noncomputable section
namespace PivotPhase
open Finset
open scoped Classical

variable {X R : Type*}

structure Petal (X R : Type*) where
  shared : X → Prop
  next : X → Prop
  hit : R → X → Prop
  bit : R → Bool

def live (D : Petal X R) (x : X) := D.next x ∨ ∃ r, D.hit r x

def joint (D : Petal X R) (x y : X) := ∃ r, D.hit r x ∧ D.hit r y

def ask (D : Petal X R) (x : X) (r : R) :=
  ¬D.hit r x ∧ ∃ y, D.hit r y

def alone (D : Petal X R) (x : X) := ∀ y, D.shared y ↔ y = x

def two (D : Petal X R) (x y : X) := x ≠ y ∧ ∀ z, D.shared z ↔ z = x ∨ z = y

structure Local (D : Petal X R) : Prop where
  narrow : (∀ x, ¬D.shared x) ∨ (∃ x, alone D x) ∨ ∃ x y, two D x y
  kept : ∀ x, D.next x → D.shared x
  privatePair : ∀ x y, x ≠ y → ¬D.shared x → ¬D.shared y →
    ∀ r s, D.hit r x → ¬D.hit r y → D.hit s y → ¬D.hit s x → D.bit r ≠ D.bit s
  together : ∀ x y, x ≠ y → D.shared x → joint D x y → ∀ r, D.hit r y → D.hit r x
  separate : ∀ x y, x ≠ y → D.shared x → D.shared y → ¬joint D x y
  cover : ∀ x y, two D x y → ∀ r, (∃ z, D.hit r z) → D.hit r x ∨ D.hit r y
  consistent : ∀ x, alone D x → ∀ r s, ask D x r → ask D x s → D.bit r = D.bit s

def pins (D : Petal X R) (c : X → Bool) := ∀ r x, D.hit r x → c x = D.bit r

def proper (D : Petal X R) (c : X → Bool) :=
  ∀ x y, x ≠ y → live D x → live D y → ¬joint D x y → c x ≠ c y

def signed (D : Petal X R) (c : X → Bool) :=
  (∀ x y, x ≠ y → D.shared x → D.shared y → c x ≠ c y) ∧
  (∀ x, alone D x → ∀ r, ask D x r → c x ≠ D.bit r)

def fixed (D : Petal X R) (c d : X → Bool) :=
  ∀ x, live D x → d x = c x

def outside (D : Petal X R) (x y : X) (a b : Bool) :=
  (∃ r, (D.hit r x ↔ a = true) ∧ (D.hit r y ↔ b = true)) ∨
  (D.next x ∧ b = false) ∨ (D.next y ∧ a = false) ∨ (a = false ∧ b = false)

def diagonal (p q a b : Bool) := (a = b ↔ p = q)

def safe (D : Petal X R) (c : X → Bool) :=
  ∀ x y, x ≠ y → ∃ a b, ¬outside D x y a b ∧ ¬diagonal (c x) (c y) a b

end PivotPhase
