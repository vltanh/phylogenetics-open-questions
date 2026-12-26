module

public import Mathlib

@[expose] public noncomputable section

namespace SparseSplits

open Finset
open scoped Classical

/-- Taxa and positions are numbered from zero. Position zero is the hybrid. -/
structure Layout (n : ℕ) (p : ℕ → ℕ) : Prop where
  lt : ∀ x, x < n → p x < n
  inj : ∀ x y, x < n → y < n → p x = p y → x = y
  onto : ∀ i, i < n → ∃ x, x < n ∧ p x = i

/-- On the linear order of nonhybrid positions the indicated side changes once. -/
def stepCut (n : ℕ) (p : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∃ k, 0 < k ∧ k+1 < n ∧
    ((∀ x, x < n → 0 < p x → (x ∈ S ↔ p x ≤ k)) ∨
     (∀ x, x < n → 0 < p x → (x ∈ S ↔ k < p x)))

def endPair (n i j : ℕ) : Prop :=
  (i = 1 ∧ (j = 0 ∨ j = 2)) ∨ (i = n-1 ∧ (j = 0 ∨ j = n-2)) ∨
  (j = 1 ∧ (i = 0 ∨ i = 2)) ∨ (j = n-1 ∧ (i = 0 ∨ i = n-2))

def anchors (n : ℕ) : Finset (Finset ℕ) :=
  {{0,1},{1,2},{0,n-1},{n-1,n-2}}

def certificate (n : ℕ) : Finset (Finset ℕ) :=
  anchors n ∪ (Icc 3 (n-4)).image (fun i => Icc 1 i)

def correct (n : ℕ) (p : ℕ → ℕ) : Prop :=
  (∀ x, x < n → p x = x) ∨
    (p 0 = 0 ∧ ∀ x, 0 < x → x < n → p x = n-x)

def identifies (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ S ∈ F, stepCut n id S) ∧
    ∀ p, Layout n p → (∀ S ∈ F, stepCut n p S) → correct n p

def separates (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ x y, x < n → y < n → x ≠ y → ∃ S ∈ F, ¬(x ∈ S ↔ y ∈ S)

def crosses (S T : Finset ℕ) (n : ℕ) : Prop :=
  (∃ x < n, x ∈ S ∧ x ∈ T) ∧ (∃ x < n, x ∈ S ∧ x ∉ T) ∧
  (∃ x < n, x ∉ S ∧ x ∈ T) ∧ (∃ x < n, x ∉ S ∧ x ∉ T)

def linked (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ f : Finset ℕ → Finset (Finset ℕ),
    (∀ S ∈ F, ∀ T ∈ F, crosses S T n → f S = f T) →
    ∀ S ∈ F, ∀ T ∈ F, f S = f T

end SparseSplits
