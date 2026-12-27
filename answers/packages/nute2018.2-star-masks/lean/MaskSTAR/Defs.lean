module
public import Mathlib
@[expose] public noncomputable section
namespace MaskSTAR
open Finset
variable {α : Type} [DecidableEq α]

def alt (S : Finset α) (f : Finset α → ℝ) :=
  ∑ B ∈ S.powerset, (-1:ℝ)^B.card * f B

def target (c : ℝ) (B : Finset α) : ℝ := if B = ∅ then 0 else c

def response (U : Finset α) (P : Finset α → ℝ) (w : Finset α → Finset α → ℝ)
    (B : Finset α) := ∑ M ∈ U.powerset, P M * w M (B ∩ M)

def inc (U : Finset α) (P : Finset α → ℝ) (S : Finset α) :=
  ∑ M ∈ U.powerset, if S ⊆ M then P M else 0

def corrected (U : Finset α) (P : Finset α → ℝ) (R : Finset α) :=
  ∑ S ∈ R.powerset, if S = ∅ then 0 else -(-1:ℝ)^S.card / inc U P S

def raw (_M R : Finset α) : ℝ := target 1 R

def pairGap (a o u v : ℝ) := o-a+u-v

end MaskSTAR
