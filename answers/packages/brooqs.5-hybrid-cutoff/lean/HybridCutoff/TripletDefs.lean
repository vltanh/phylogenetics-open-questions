module

public import HybridCutoff.Defs

@[expose] public noncomputable section

namespace HybridCutoff

/-- The false row records cherry probabilities and the true row records
their first moments weighted by the final coalescence score. Each position
is indexed by the label excluded from the cherry. -/
abbrev Triple := Bool → Fin 3 → ℝ

structure Routes where
  i : Fin 3
  j : Fin 3
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  base : ℝ
  baseWeight : ℝ

/-- Early cherry masses a,b and their conditional late scores u,v.
The exchangeable remainder contributes uniformly in each row. -/
def Routes.moments (R : Routes) : Triple :=
  fun w k => (if w then R.baseWeight else R.base) +
    (if k = R.i then R.a * (if w then R.u else 1) else 0) +
    (if k = R.j then R.b * (if w then R.v else 1) else 0)

/-- Either both parental histories favor the same cherry, or they favor
distinct cherries. In the latter case the third lineage enters at the
source on both histories or only on the second one. -/
def Routes.geometry {d : ℕ} (R : Routes) (name : Fin 3 → Fin d) (h : Fin d) : Prop :=
  0 < R.a ∧ 0 < R.b ∧
    (R.i = R.j ∨
      (R.u = R.v ∧ ∀ k, k ≠ R.i → k ≠ R.j → name k = h) ∨
      (R.u < R.v ∧ name R.j = h))

def Routes.margin (R : Routes) (η : ℝ) : Prop :=
  R.i ≠ R.j → R.u < R.v → 16 * η < R.a * R.b * (R.v - R.u)

def Routes.witness (R : Routes) (η : ℝ) : Prop :=
  R.i ≠ R.j ∧ R.i ≠ 0 ∧ R.j ≠ 0 ∧ 4 * η < R.a ∧ 4 * η < R.b

def contrast (S : Triple) : ℝ :=
  (S true 1 - S true 0) * (S false 2 - S false 0) -
  (S true 2 - S true 0) * (S false 1 - S false 0)

/-- A report with orientation zero as the candidate baseline. -/
def report {d : ℕ} (name : Fin 3 → Fin d) (S : Triple) (η : ℝ) : Option (Fin d) :=
  if S false 0 + 2*η < S false 1 ∧ S false 0 + 2*η < S false 2 then
    if 8*η < contrast S then some (name 1)
    else if contrast S < -(8*η) then some (name 2)
    else some (name 0)
  else none

def reports {d : ℕ} {J : Type*} (names : J → Fin 3 → Fin d) (x : J → Triple) (η : ℝ) :
    Set (Fin d) :=
  {h | ∃ j, report (names j) (x j) η = some h}

def tripleMeans {J : Type*} {n : ℕ} (x : Fin n → J → Triple) : J → Triple :=
  fun j w i => (∑ k, x k j w i) / (n : ℝ)

/-- One parental history. The early and exchangeable events have masses p
and 1-p respectively, with conditional mean scores u and g. -/
def parental (i : Fin 3) (p u g : ℝ) : Triple :=
  fun w k => (if k = i then p * (if w then u else 1) else 0) +
    (1-p)/3 * (if w then g else 1)

def pool (i j : Fin 3) (γ p q u v g l : ℝ) : Routes where
  i := i
  j := j
  a := γ * p
  b := (1-γ) * q
  u := u
  v := v
  base := γ * (1-p) / 3 + (1-γ) * (1-q) / 3
  baseWeight := γ * (1-p) / 3 * g + (1-γ) * (1-q) / 3 * l

end HybridCutoff
