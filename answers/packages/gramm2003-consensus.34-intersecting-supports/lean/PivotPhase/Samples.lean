module
public import PivotPhase.Defs
@[expose] public noncomputable section
namespace PivotPhase
open Finset
open scoped Classical

variable {X R : Type*}

def gives (D : Petal X R) (U : Finset X) (V : Finset R) (x y : X) :=
  x ∈ U ∨ ∃ r ∈ V, D.hit r x ∧ ¬D.hit r y

def witness (D : Petal X R) (U : Finset X) (V : Finset R) (c : X → Bool) :=
  (∀ x y, x ≠ y → gives D U V x y → gives D U V y x → c x ≠ c y) ∧
  (∀ x y, x ≠ y → x ∈ U → gives D U V y x → ∀ r ∈ V, D.hit r y → ¬D.hit r x) ∧
  (∀ r ∈ V, ∀ y, D.hit r y → ((U = ∅ ∧ ¬D.shared y) ∨ ∃ x ∈ U, x ≠ y) → c y = D.bit r)

def samples (D : Petal X R) :=
  ∀ (U : Finset X) (V : Finset R), (∀ x ∈ U, D.shared x) →
    U.card + V.card ≤ 3 → (U = ∅ → V.card ≤ 2) → ∃ c, witness D U V c

def consistent {V : Type*} (edges : V → V → Bool → Prop)
    (kept : V → Prop) (color : V → Bool) :=
  ∀ u v e, kept u → kept v → edges u v e → (color u ^^ color v) = e

def separates {V : Type*} (edges : V → V → Bool → Prop)
    (kept : V → Prop) (side : V → Bool) :=
  ∀ u v e, kept u → kept v → edges u v e → side u = side v

end PivotPhase
