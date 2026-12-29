module

public import SprtaAugmentation.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace SprtaAugmentation

variable {E : Type*}

def Restrict (R : E → E → Prop) (S : Finset E) (x y : E) : Prop :=
  R x y ∧ x ∈ S ∧ y ∈ S

def Same (R : E → E → Prop) (x y : E) : Prop := Walk R x y ∧ Walk R y x

def Components (R : E → E → Prop) (C : Finset (Finset E)) : Prop :=
  (∀ x, ∃ c ∈ C, x ∈ c) ∧
  (∀ c ∈ C, ∀ x ∈ c, ∀ y, y ∈ c ↔ Same R x y)

def Table [DecidableEq E] (R : E → E → Prop) (good : Finset E → Prop) : Prop :=
  good ∅ ∧ ∀ S : Finset E, S.Nonempty →
    (good S ↔ ∃ x ∈ S, (∀ y ∈ S, ¬ R x y) ∧ good (S.erase x))

def mass (w : E → ℚ) (S : Finset E) : ℚ := ∑ i ∈ S, w i

def Best (good : Finset E → Prop) (w : E → ℚ) (c s : Finset E) : Prop :=
  s ⊆ c ∧ good s ∧ ∀ t ⊆ c, good t → mass w t ≤ mass w s

end SprtaAugmentation
