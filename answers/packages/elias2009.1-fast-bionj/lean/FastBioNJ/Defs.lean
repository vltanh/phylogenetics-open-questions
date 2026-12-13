import Mathlib

open scoped BigOperators

namespace FastBioNJ

def rowSum {α : Type} (A : Finset α) (d : α → α → ℝ) (i : α) : ℝ :=
  ∑ k ∈ A, d i k

def qScore {α : Type} (A : Finset α) (d : α → α → ℝ) (i j : α) : ℝ :=
  ((A.card : ℝ) - 2) * d i j - rowSum A d i - rowSum A d j

def shifted {α : Type} [DecidableEq α] (d : α → α → ℝ) (s : α → ℝ)
    (i j : α) : ℝ :=
  if i = j then d i j else d i j + s i + s j

def reducedEntry (di dj ai aj w : ℝ) : ℝ :=
  w * (di - ai) + (1 - w) * (dj - aj)

def reducedVariance (vi vj vij w : ℝ) : ℝ :=
  w * vi + (1 - w) * vj - w * (1 - w) * vij

def convexError (ei ej w : ℝ) : ℝ :=
  w * ei + (1 - w) * ej

def pairKeyLE {α : Type} [LinearOrder α] (p q : α × α) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

def chooses {α : Type} [LinearOrder α] (C : Finset (α × α)) (q : α × α → ℝ)
    (p : α × α) : Prop :=
  p ∈ C ∧ ∀ x ∈ C, q p ≤ q x ∧ (q p = q x → pairKeyLE p x)

def visibleUpdate {α : Type} [DecidableEq α]
    (C : Finset (α × α)) (a b : α) (newPair : α × α) : Finset (α × α) :=
  insert newPair (C.filter (fun p => p.1 ≠ a ∧ p.2 ≠ a ∧ p.1 ≠ b ∧ p.2 ≠ b))

end FastBioNJ
