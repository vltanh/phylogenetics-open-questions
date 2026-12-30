module

public import CalibratedGap.ScoreDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

variable {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type} [∀ i, Fintype (β i)]

abbrev Rest (β : ι → Type) (i : ι) := (j : {j // j ≠ i}) → β j

def joint (p : ∀ i, β i → ℝ) (x : ∀ i, β i) : ℝ := ∏ i, p i (x i)

def join (i : ι) (x : β i) (y : Rest β i) := (Equiv.piSplitAt i β).symm (x,y)

def oneRow (b : Row) (j : Fin 3) := (b j : ℝ) / ∑ k, (b k : ℝ)

def rowTilt (b : Row) (x : ℝ) (f : ℕ → ℝ) (v : ↥(orbit b)) := nullRowMass x f v.val

end CalibratedGap
