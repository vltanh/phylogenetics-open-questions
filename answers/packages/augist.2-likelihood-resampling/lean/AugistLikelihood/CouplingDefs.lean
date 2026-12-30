module

public import AugistLikelihood.Defs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace AugistLikelihood

/-- A probability law on blocks with given finite linear constraints. -/
def admissible {Ω I : Type*} [Fintype Ω] (features : I → Ω → ℝ)
    (q : I → ℝ) (p : Ω → ℝ) : Prop :=
  (∀ g, 0 ≤ p g) ∧ (∑ g, p g) = 1 ∧
  ∀ i, (∑ g, p g * features i g) = q i

/-- Additive upper or lower estimate as a function on blocks. -/
def envelope {Ω I : Type*} [Fintype I] (features : I → Ω → ℝ)
    (offset : ℝ) (u : I → ℝ) (g : Ω) : ℝ :=
  offset + ∑ i, u i * features i g

def expectedEnvelope {I : Type*} [Fintype I] (q : I → ℝ) (offset : ℝ) (u : I → ℝ) : ℝ :=
  offset + ∑ i, u i * q i

abbrev Sample := Fin 3 → Bool

def voteScore (x : ℝ) (g : Sample) (a : Bool) : ℝ :=
  ∏ i : Fin 3, if g i = a then 1 - 2*x/3 else x/3

def marginal (i : Fin 3) (g : Sample) : ℝ := if g i then 1 else 0

def majority (g : Sample) : ℝ := if 2 ≤ countA g then 1 else 0

def layerLaw (p w : ℝ) (g : Sample) : ℝ :=
  let s := 3*p - 2*w
  if countA g = 0 then (1-w)*(1-s)
  else if countA g = 1 then (1-w)*s/3
  else if countA g = 2 then w*(1-s)/3
  else w*s

def independentVotes (p : ℝ) (g : Sample) : ℝ :=
  ∏ i, if g i then p else 1-p

end AugistLikelihood
