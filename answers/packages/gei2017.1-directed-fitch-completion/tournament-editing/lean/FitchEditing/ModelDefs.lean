module

public import FitchEditing.Defs

@[expose] public section

namespace FitchEditing

variable {V : Type}

def Coded (R : Rel V) : Prop :=
  ∃ q : V → List ℕ, ∀ x y, R x y = true ↔ ¬ q y <+: q x

/-- The path addresses are prefix-free. Marks label the entering edges of prefixes. -/
structure Addresses (V : Type) where
  path : V → List ℕ
  sep : ∀ x y, path x <+: path y → x = y
  marks : List (List ℕ)

def Explained (R : Rel V) : Prop :=
  ∃ t : Addresses V, ∀ x y, R x y = true ↔
    ∃ p ∈ t.marks, p <+: t.path y ∧ ¬ p <+: t.path x

def Binary (R : Rel V) : Prop :=
  ∃ (s : Shape) (lab : s.Leaf ≃ V) (t : MarkedTree s), ∀ x y, R (lab x) (lab y) = t.xenology x y

def FitchRelation (R : Rel V) : Prop :=
  ∃ (s : Shape) (lab : s.Leaf ≃ V) (c : Cotree s), c.Fitch ∧ ∀ x y, R (lab x) (lab y) = c.arc x y

variable [Fintype V]

def charge (T R : Rel V) (w : Weight V) : ℕ :=
  ∑ x, ∑ y, mismatch (T x y) (R x y) (w x y)

/-- Charge for the directed entries present in the first relation only. -/
def difference (T R : Rel V) (w : Weight V) : ℕ :=
  ∑ x, ∑ y, if T x y && !R x y then w x y else 0

def Edits (T : Rel V) (w : Weight V) (b : ℕ) : Prop :=
  ∃ R, Explained R ∧ charge T R w ≤ b

def Caps (T : Rel V) (w : Weight V) (j k : ℕ) : Prop :=
  ∃ R, Explained R ∧ difference T R w ≤ j ∧ difference R T w ≤ k

abbrev Position (V : Type) [Fintype V] := V ≃ Fin (Fintype.card V)

def inOrder (p : Position V) : Rel V := fun x y => decide (p x < p y)

def reversals (T : Rel V) (w : Weight V) (p : Position V) : ℕ :=
  ∑ x, ∑ y, if T x y && decide (p y < p x) then w x y else 0

def FAST (T : Rel V) (w : Weight V) (k : ℕ) : Prop :=
  ∃ p : Position V, reversals T w p ≤ k

end FitchEditing
