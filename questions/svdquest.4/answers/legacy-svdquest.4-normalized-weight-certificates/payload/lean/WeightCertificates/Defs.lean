import Mathlib

noncomputable section

/-!
# Definitions for normalized quartet-weight certificates

The candidate type is intentionally abstract.  An application supplies each candidate tree's
three-way quartet signature; no tree-identification or coalescent theorem is assumed or claimed
by the deterministic certificate.  The manuscript uses exactly this finite-profile formulation.
-/

namespace WeightCertificates

open scoped BigOperators

-- BEGIN SHARED DEFINITIONS

abbrev Row := Fin 3 → ℝ

def Inside (lo hi r : Row) : Prop :=
  ∀ j, lo j ≤ r j ∧ r j ≤ hi j

def PositiveBox (lo hi : Row) : Prop :=
  ∀ j, 0 < lo j ∧ lo j ≤ hi j

def weight (r : Row) (j : Fin 3) : ℝ :=
  r j / (r 0 + r 1 + r 2)

def comparison (a b c : ℝ) : ℝ := (b - a) / (a + b + c)

def otherEndpoint (a b lo hi : ℝ) : ℝ := if a ≤ b then lo else hi

def third (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

/-- An attaining row for the largest advantage of `b` over `a`. -/
def rowWitness (lo hi : Row) (a b : Fin 3) : Row := fun j =>
  if j = a then lo j else if j = b then hi j
  else otherEndpoint (lo a) (hi b) (lo j) (hi j)

def rowBound (lo hi : Row) (a b : Fin 3) : ℝ :=
  weight (rowWitness lo hi a b) b - weight (rowWitness lo hi a b) a

def score {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (r : Q → Row) (t : T) : ℝ :=
  ∑ q, weight (r q) (view t q)

def boundScore {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (lo hi : Q → Row) (target t : T) : ℝ :=
  ∑ q, rowBound (lo q) (hi q) (view target q) (view t q)

def Feasible {Q : Type*} (lo hi r : Q → Row) : Prop :=
  ∀ q, Inside (lo q) (hi q) (r q)

def RobustUnique {Q T : Type*} [Fintype Q]
    (C : Finset T) (view : T → Q → Fin 3) (lo hi : Q → Row) (target : T) : Prop :=
  ∀ r, Feasible lo hi r → ∀ t ∈ C, t ≠ target → score view r t < score view r target

def RobustOptimal {Q T : Type*} [Fintype Q]
    (C : Finset T) (view : T → Q → Fin 3) (lo hi : Q → Row) (target : T) : Prop :=
  ∀ r, Feasible lo hi r → ∀ t ∈ C, score view r t ≤ score view r target

def linearScore {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (w : Q → Fin 3 → ℝ) (t : T) : ℝ :=
  ∑ q, w q (view t q)

-- END SHARED DEFINITIONS

end WeightCertificates
