module

public import SweepTracts.MosaicDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {S I A : Type*}

def score (C : S → Bool) (x : S) : ℝ := if C x then 1 else 0

def conditioned (π : S → ℝ) (C : S → Bool) (p : ℝ) (x : S) : ℝ :=
  π x * score C x / p

open Polynomial

def linkage [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A → ℝ) (C : (I → A) → Bool) (ν : (I → A) → ℝ) : Polynomial ℝ :=
  ∑ x, ∑ J : Finset I, Polynomial.C (ν x * level w (score C) J x) * X ^ J.card

end SweepTracts
