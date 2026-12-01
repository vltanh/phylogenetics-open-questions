module
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace RawBackbone

def Optimal {α : Type*} (valid : α → Prop) (score : α → ℕ) (x : α) : Prop :=
  valid x ∧ ∀ y, valid y → score y ≤ score x

def Cut (r : ℕ → ℕ → Prop) (s t : ℕ) (C : Set ℕ) : Prop :=
  s ∈ C ∧ t ∉ C ∧ ∀ u ∈ C, ∀ v, r u v → v ∈ C

def low (r : ℕ → ℕ → Prop) (s : ℕ) : Set ℕ := {v | r s v}
def high (r : ℕ → ℕ → Prop) (t : ℕ) : Set ℕ := {v | ¬r v t}
def picked (left C : Set ℕ) (v : ℕ) : Prop :=
  (v ∈ left ∧ v ∈ C) ∨ (v ∉ left ∧ v ∉ C)

inductive RawRow where
  | anchor
  | personal (owner : ℕ)
  | both (first second : ℕ)

def entry (bad : ℕ → ℕ → Prop) (v : ℕ) : RawRow → Prop
  | .anchor => False
  | .personal u => v = u
  | .both a b => bad a b ∧ (v = a ∨ v = b)

def fourPatterns (bad : ℕ → ℕ → Prop) (u v : ℕ) : Prop :=
  (∃ a, entry bad u a ∧ entry bad v a) ∧
  (∃ b, entry bad u b ∧ ¬entry bad v b) ∧
  (∃ c, ¬entry bad u c ∧ entry bad v c) ∧
  (∃ d, ¬entry bad u d ∧ ¬entry bad v d)

end RawBackbone
-- END SHARED DEFINITIONS
