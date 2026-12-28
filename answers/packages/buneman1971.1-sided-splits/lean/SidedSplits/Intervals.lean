module
public import SidedSplits.Core
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SidedSplits
open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] [Fintype X]

def directed (w : Finset X → ℝ) (x y : X) :=
  ∑ A ∈ (univ : Finset X).powerset, if x ∈ A ∧ y ∉ A then w A else 0

def window (w : Finset X → ℝ) (x y : X) (A : Finset X) :=
  if x ∈ A ∧ y ∉ A then w A else 0

def orderedBy (w : Finset X → ℝ) (f : X → ℝ) :=
  ∀ A, 0 < w A → ∀ b ∈ A, ∀ c ∉ A, w A ≤ f c - f b

def tightOn (w : Finset X → ℝ) (f : X → ℝ) (x y : X) :=
  ∀ A : Finset X, x ∈ A → y ∉ A → ∀ r : ℝ, 0 < r →
    (∀ b ∈ A, ∀ c ∉ A, r ≤ f c - f b) → r ≤ w A

def Flat (D : Dissimilarity X) : Prop :=
  ∀ x y z, 0 < D x y → 0 < D x z → D x y = D x z

def radius (D : Dissimilarity X) (t : ℝ) (x y z : X) :=
  contrast D t x x z y

def Fits (D : Dissimilarity X) (t : ℝ) (w : Finset X → ℝ) : Prop :=
  ∀ A, 0 < w A → ∀ a ∈ A, ∀ b ∈ A, ∀ c ∉ A, ∀ d ∉ A, w A ≤ contrast D t a b c d

end SidedSplits
