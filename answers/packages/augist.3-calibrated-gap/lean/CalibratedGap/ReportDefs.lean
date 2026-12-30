module

public import CalibratedGap.ScoreDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

variable {Ω G : Type} [Fintype Ω] [Fintype G]

def average (p X : G → ℝ) : ℝ := ∑ g, p g * X g

def report (R : Ω → G → ℝ) (Y : G → ℝ) (w : Ω) := average (R w) Y

def marginal (μ : Ω → ℝ) (R : Ω → G → ℝ) (g : G) := ∑ w, μ w * R w g

def stopLoss (Q Y : G → ℝ) (c : ℝ) := average Q (fun g => max (Y g - c) 0)

def discrepancy (p q : G → ℝ) (κ : ℝ) := ∑ g, max (p g - κ * q g) 0

def massAbove (Q Y : G → ℝ) (t c : ℝ) :=
  ∑ g, if c < Y g then Q g * (Y g - t) else 0

def massFrom (Q Y : G → ℝ) (t c : ℝ) :=
  ∑ g, if c ≤ Y g then Q g * (Y g - t) else 0

def scaled (Q u : G → ℝ) (g : G) :=
  if (∑ k, u k) = 0 then Q g else u g / ∑ k, u k

def binaryMass (u : G → ℝ) (w : Bool) := if w then ∑ g, u g else 1 - ∑ g, u g

def binaryReport (Q u : G → ℝ) (w : Bool) :=
  if w then scaled Q u else scaled Q (Q-u)

end CalibratedGap
