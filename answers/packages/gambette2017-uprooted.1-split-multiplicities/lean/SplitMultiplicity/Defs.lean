import Mathlib

open scoped BigOperators

/-!
Finite multiplicity coordinates of bridge contractions. The graph quotient and
minimal-cut semantics are in BridgeCuts. A coordinate is a leaf split; `fixed`
counts persistent bonds, and each retained optional bridge contributes one.
-/
namespace SplitMultiplicity

variable {α : Type*} [DecidableEq α]

def profile (fixed : α → ℕ) (retained : Finset α) (s : α) : ℕ :=
  fixed s + if s ∈ retained then 1 else 0

def admissible (fixed : α → ℕ) (optional : Finset α) (m : α → ℕ) : Prop :=
  (∀ s ∈ optional, m s = fixed s ∨ m s = fixed s + 1) ∧
  (∀ s ∉ optional, m s = fixed s)

def decode (fixed : α → ℕ) (optional : Finset α) (m : α → ℕ) : Finset α :=
  optional.filter (fun s => m s = fixed s + 1)

def positiveSupport [Fintype α] (m : α → ℕ) : Finset α :=
  Finset.univ.filter (fun s => 0 < m s)

def profileDistance [Fintype α] (m m' : α → ℕ) : ℕ :=
  ∑ s, Nat.dist (m s) (m' s)

def changed (a b : Finset α) : Finset α :=
  (a \ b) ∪ (b \ a)

end SplitMultiplicity
