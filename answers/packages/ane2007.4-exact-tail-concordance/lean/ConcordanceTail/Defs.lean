import Mathlib

open scoped BigOperators

namespace ConcordanceTail

variable {T : Type} [Fintype T] [DecidableEq T]

noncomputable section

def total (x : T → ℝ) : ℝ := ∑ t : T, x t

def sumOn (A : Finset T) (x : T → ℝ) : ℝ := ∑ t ∈ A, x t

def norm (x : T → ℝ) (t : T) : ℝ := x t / total x

def tv {X : Type} [Fintype X] (p q : X → ℝ) : ℝ :=
  (∑ x : X, |p x - q x|) / 2

def likelihoodWeight (α : ℝ) (b L : T → ℝ) (n : T → ℕ) (t : T) : ℝ :=
  (α * b t + n t) * L t

def envelopeMass (α U : ℝ) (b : T → ℝ) (B : Finset T) : ℝ :=
  α * U * sumOn (Finset.univ \ B) b

def trialMass (α U : ℝ) (b L : T → ℝ) (n : T → ℕ) (B : Finset T) (t : T) : ℝ :=
  let w := likelihoodWeight α b L n
  let E := envelopeMass α U b B
  let S := sumOn B w + E
  if t ∈ B then w t / S
  else E / S * (b t / sumOn (Finset.univ \ B) b) * (L t / U)

def tailTrial (α U : ℝ) (b L : T → ℝ) (n : T → ℕ) (B : Finset T) : ℝ :=
  let E := envelopeMass α U b B
  E / (sumOn B (likelihoodWeight α b L n) + E)

def repeatMass (p : T → ℝ) (t : T) : ℝ :=
  ∑' k : ℕ, (1 - total p)^k * p t

def repeatTailCalls (p : T → ℝ) (e : ℝ) : ℝ :=
  ∑' k : ℕ, (1 - total p)^k * e

def complementRank (B : Finset ℕ) (index : ℕ) : ℕ :=
  index + (B.filter (fun x => x - (B.filter (· < x)).card ≤ index)).card

def rising (x : ℝ) (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, (x + j)

def occupancy {g : ℕ} (z : Fin g → T) (t : T) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => z i = t)).card

def otherOccupancy {g : ℕ} (z : Fin g → T) (i : Fin g) (t : T) : ℕ := by
  classical
  exact ((Finset.univ.erase i).filter (fun j => z j = t)).card

def jointWeight {g : ℕ} (α : ℝ) (b : T → ℝ) (L : Fin g → T → ℝ)
    (z : Fin g → T) : ℝ :=
  (∏ t : T, rising (α * b t) (occupancy z t)) * ∏ i : Fin g, L i (z i)

def conditional {g : ℕ} (α : ℝ) (b : T → ℝ) (L : Fin g → T → ℝ)
    (z : Fin g → T) (i : Fin g) : T → ℝ :=
  norm (likelihoodWeight α b (L i) (otherOccupancy z i))

def randomScan {g : ℕ} (α : ℝ) (b : T → ℝ) (L : Fin g → T → ℝ)
    (z y : Fin g → T) : ℝ := by
  classical
  exact (∑ i : Fin g, if ∀ j, j ≠ i → z j = y j then conditional α b L z i (y i) else 0) / g

def step {X : Type} [Fintype X] (K : X → X → ℝ) (p : X → ℝ) (y : X) : ℝ :=
  ∑ x : X, p x * K x y

def pointLaw {X : Type} (x : X) (y : X) : ℝ := by
  classical
  exact if x = y then 1 else 0

def onSupport {X : Type} (S : X → Prop) (p : X → ℝ) (x : X) : ℝ := by
  classical
  exact if S x then p x else 0

def truncatedRay (ε : ℝ) (i : Fin 2) (t : Fin 3) : ℝ :=
  if t.val = 2 then ε else if t.val = i.val then 1 else ε^4

def singleOmission (ε : ℝ) : ℝ := (ε + ε^4) / (1 + ε + ε^4)

end
end ConcordanceTail
