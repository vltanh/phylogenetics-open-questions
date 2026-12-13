import Mathlib

open scoped BigOperators
noncomputable section

namespace CamusCollapse

abbrev Label := Fin 3
abbrev Vector := Label → ℝ

def distribution (f : Vector) : Prop :=
  (∀ q, 0 ≤ f q) ∧ ∑ q, f q = 1

def contaminated (p : Vector) (η : ℝ) (u : Vector) : Vector :=
  fun q => (1 - η) * p q + η * u q

def gap (t : ℝ) (f : Vector) (b c : Label) : ℝ :=
  (1 - t) * f b - (1 + t) * f c

/-- A sorted permutation permits all orders of tied labels. -/
def ranked (f : Vector) (σ : Equiv.Perm Label) : Prop :=
  f (σ 1) ≤ f (σ 0) ∧ f (σ 2) ≤ f (σ 1)

noncomputable def keep (t : ℝ) (f : Vector) (σ : Equiv.Perm Label) : Finset Label :=
  if gap t f (σ 1) (σ 2) > 0 then {σ 0, σ 1} else {σ 0}

def stableUnder (t : ℝ) (p : Vector) (η : ℝ) (desired : Finset Label) : Prop :=
  ∀ u : Vector, distribution u →
    ∀ σ, ranked (contaminated p η u) σ → keep t (contaminated p η u) σ = desired

def retention (η a b : ℝ) : ℝ := (1 - η) * a + η * b

def retainedError (η a b : ℝ) : ℝ := η * b / retention η a b

def trueLaw : Vector := ![3/5, 8/25, 2/25]

/-- Marginal quartet law given a displayed resolution and exp(-branch length). -/
noncomputable def mscLaw (displayed : Label) (x : ℝ) : Vector :=
  fun q => (if q = displayed then 1 - x else 0) + x / 3

noncomputable def networkLaw : Vector :=
  fun q => (13/20) * mscLaw 0 (1/5) q + (7/20) * mscLaw 1 (11/35) q

def helpHigh : Vector := fun q => trueLaw q / 2
def harmHigh : Vector := ![3/5, 1/25, 1/25]

def helpWrong : Label → Label := ![2, 2, 0]
def harmWrong : Label → Label := ![1, 0, 0]

/-- Unconditional estimated-label frequencies with exact high support and
conditional low-support correctness 11/20. -/
noncomputable def estimated (high : Vector) (wrong : Label → Label) : Vector :=
  fun q => high q + (11/20) * (trueLaw q - high q) +
    ∑ j, if wrong j = q then (9/20) * (trueLaw j - high j) else 0

def keepAlways (f : Vector) (S : Finset Label) : Prop :=
  ∀ σ, ranked f σ → keep (1/2) f σ = S

end CamusCollapse
