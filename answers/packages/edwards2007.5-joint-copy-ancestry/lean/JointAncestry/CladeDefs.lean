module

public import JointAncestry.Defs

@[expose] public section
noncomputable section
open scoped Classical
namespace JointAncestry

/-- For distinct labels, H x y is their smallest common cluster. -/
structure Resolved {X : Type*} (H : X → X → Set X) : Prop where
  self : ∀ x, H x x = {x}
  left : ∀ x y, x ∈ H x y
  symm : ∀ x y, H x y = H y x
  split : ∀ x y z, x ≠ y → z ≠ x → z ≠ y → z ∈ H x y →
    y ∉ H x z ∨ x ∉ H y z

def decode {X : Type*} (s : X → X → ℝ) (x y : X) : Set X :=
  if x = y then {x} else
    {z | z = x ∨ z = y ∨ ¬(s x z < s x y ∧ s y z < s x y)}

def score {X S : Type*} (f : X → S) (n : ℕ) (gs : Fin n → Genome S) (x y : X) : ℝ :=
  ∑ i, spin (gs i (f x)) * spin (gs i (f y))

def contests {X : Type*} (H : X → X → Set X) : Set (X × X × X) :=
  {t | t.1 ≠ t.2.1 ∧ t.2.2 ∉ H t.1 t.2.1}


end JointAncestry
end
