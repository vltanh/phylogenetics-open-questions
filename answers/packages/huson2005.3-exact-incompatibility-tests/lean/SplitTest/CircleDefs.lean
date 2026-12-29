module

public import SplitTest.Defs

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

inductive IntervalTriangulation : ℕ → ℕ → Finset (ℕ × ℕ) → Prop
  | side (i : ℕ) : IntervalTriangulation i (i + 1) ∅
  | split {i k j : ℕ} {L R : Finset (ℕ × ℕ)} (hik : i < k) (hkj : k < j)
      (left : IntervalTriangulation i k L) (right : IntervalTriangulation k j R) :
      IntervalTriangulation i j (insert (i,j) (L ∪ R))

variable {E : Type*}

def internal (n : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1+1 < e.2 ∧ e.2 < n ∧ e ≠ (0,n-1)

def labels (n : ℕ) (D : E ↪ ℕ × ℕ) : Prop :=
  ∀ a, (∃ i, D i = a) ↔ internal n a

def interlaces (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2

def crosses (D : E ↪ ℕ × ℕ) (i j : E) : Prop :=
  interlaces (D i) (D j) ∨ interlaces (D j) (D i)

def separates (a : ℕ × ℕ) (x : ℕ) : Prop := a.1 ≤ x ∧ x < a.2

def incompatible (n : ℕ) (a b : ℕ × ℕ) : Prop :=
  (∃ x < n, separates a x ∧ separates b x) ∧
  (∃ x < n, separates a x ∧ ¬separates b x) ∧
  (∃ x < n, ¬separates a x ∧ separates b x) ∧
  (∃ x < n, ¬separates a x ∧ ¬separates b x)

def diagonalCount (n : ℕ) : ℕ := n * (n - 3) / 2

def fan (n i : ℕ) := (Ico (i+2) n).image fun j => (i,j)

def allChords (n : ℕ) := (range (n-2)).biUnion (fan n)

def complete (n : ℕ) (D : E ↪ ℕ × ℕ) (S : Finset E) :=
  IntervalTriangulation 0 (n-1) (insert (0,n-1) (S.map D))

def factor (D : E ↪ ℕ × ℕ) (q : ℕ → ℕ → ℝ) (e : E) := q (D e).1 (D e).2

def Certificate (n : ℕ) (q B : ℕ → ℕ → ℝ) :=
  (∀ i, i+1 < n → B i (i+1) = 1) ∧
  (∀ i k j, i < k → k < j → j < n → q i j * (B i k * B k j) ≤ B i j) ∧
  ∀ i j, i+1 < j → j < n → ∃ k, i < k ∧ k < j ∧ B i j = q i j * (B i k * B k j)

end SplitTest
