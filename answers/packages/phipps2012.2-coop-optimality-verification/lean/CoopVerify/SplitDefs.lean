module

public import CoopVerify.FanDefs
public import CoopVerify.DualDefs

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

variable {α β : Type}

def Isolates (s : α → Bool) (x a b : α) : Prop := s x ≠ s a ∧ s x ≠ s b

def NotAlternating (s : α → Bool) (x y u v : α) : Prop :=
  (s x = s u ∧ s y = s v) → s x = s y

def contribution (s : α → Bool) (x y u v : α) : Prop :=
  s x ≠ s y ∧ s u ≠ s v

def splitSum [Fintype β] (s : β → α → Bool) (w : β → ℝ≥0) (x y : α) :=
  ∑ i, w i * (delta (s i x) (s i y) : ℝ≥0)

/-- A side contributes all its spokes and only the pairs strictly shorter than the route via x. -/
def SideRoute (D : α → α → ℝ≥0) (x : α) (A : Set α) (a b : α) :=
  a ∈ A ∧ (b = x ∨ (b ∈ A ∧ D a b < D a x + D x b))

def Across (D : α → α → ℝ≥0) (x : α) (A B : Set α) :=
  ∀ a ∈ A, ∀ b ∈ B, D a b = D a x + D x b

def Positive (G : Graph) := ∀ e ∈ G, 0 < e.length

end
end CoopVerify
