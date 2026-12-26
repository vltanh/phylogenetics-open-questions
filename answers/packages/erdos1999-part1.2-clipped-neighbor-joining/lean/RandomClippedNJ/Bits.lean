module
public import RandomClippedNJ.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

def bitMass {I : Type} [Fintype I] (p : I → ℝ) (x : I → Bool) :=
  ∏ i, if x i then p i else 1 - p i

def bitMean {I : Type} [Fintype I] (p : I → ℝ) (F : (I → Bool) → ℝ) :=
  ∑ x, bitMass p x * F x

def bitCount {I : Type} [Fintype I] (x : I → Bool) : ℕ :=
  (univ.filter (fun i => x i = true)).card

def centered {I : Type} (p : I → ℝ) (i : I) (x : I → Bool) :=
  (if x i then (1 : ℝ) else 0) - p i

def mixedBits {L : ℕ} (ρ : ℝ) (z : Fin L → Bool) (i : Fin L) :=
  if z i then (1 + ρ)/2 else (1 - ρ)/2

end RandomClippedNJ
