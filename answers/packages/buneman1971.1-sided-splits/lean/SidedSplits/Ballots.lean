module
public import SidedSplits.Intervals
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SidedSplits
open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] [Fintype X]

def separated (f : X → ℝ) (A : Finset X) (r : ℝ) : Prop :=
  ∀ b ∈ A, ∀ c ∉ A, r ≤ f c - f b

def votes (D : Dissimilarity X) (t : ℝ) (A : Finset X) (r : ℝ) :=
  ((A ×ˢ (univ \ A))).filter fun p => separated (radius D t p.1 p.2) A r

def minGap (f : X → ℝ) (A : Finset X) :=
  sInf {r | ∃ c ∉ A, r = f c} - sSup {r | ∃ b ∈ A, r = f b}

end SidedSplits
