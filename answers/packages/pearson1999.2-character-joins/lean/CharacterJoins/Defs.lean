module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace CharacterJoinsChallenge

noncomputable section

abbrev Allowed (s : ℕ) := Finset (Fin s)
abbrev Signature (m s : ℕ) := Fin m → Allowed s
abbrev Weights (m : ℕ) := Fin m → ℕ

def unitCost {s : ℕ} (a b : Fin s) : ℕ := if a = b then 0 else 1

def minimizingStates {s : ℕ} (admissible : Allowed s) (inside : Fin s → ℕ) (best : ℕ) :
    Allowed s := admissible.filter (fun root => inside root = best)

def attachCost {s : ℕ} (possible : Allowed s) (a : Fin s) : ℕ :=
  if a ∈ possible then 0 else 1

def mergedStates {s : ℕ} (left right : Allowed s) : Allowed s :=
  if (left ∩ right).Nonempty then left ∩ right else left ∪ right

def mergedCharge {s : ℕ} (left right : Allowed s) : ℕ :=
  if (left ∩ right).Nonempty then 0 else 1

def boundaryCost {m s : ℕ} (weights : Weights m) (shape : Signature m s) (inside : ℤ)
    (ancestral : Fin m → Fin s) : ℤ :=
  inside + ∑ i, (weights i : ℤ) * (attachCost (shape i) (ancestral i) : ℤ)

def boundaryMargin {m s : ℕ} (weights : Weights m) (left right : Signature m s) : ℤ :=
  ∑ i, if (right i \ left i).Nonempty then (weights i : ℤ) else 0

def twoExtraLeaves {s : ℕ} (possible : Allowed s) (state candidate : Fin s) : ℕ :=
  attachCost possible candidate + 2 * unitCost state candidate

def shares {n : ℕ} (reference candidate : Finset (Finset (Fin n))) : ℕ :=
  (reference ∩ candidate).card

def splitDistance {n : ℕ} (reference candidate : Finset (Finset (Fin n))) : ℕ :=
  (reference \ candidate).card + (candidate \ reference).card

abbrev Kernel (s : ℕ) := Fin s → Fin s → ℝ
abbrev Vector (s : ℕ) := Fin s → ℝ
abbrev Profiles (m s : ℕ) := Fin m → Vector s

def transfer {s : ℕ} (kernel : Kernel s) (v : Vector s) : Vector s :=
  fun i => ∑ j, kernel i j * v j

def joinProfile {m s : ℕ} (leftEdge rightEdge : Kernel s) (left right : Profiles m s) :
    Profiles m s :=
  fun i a => transfer leftEdge (left i) a * transfer rightEdge (right i) a

def multiplyScale {m s : ℕ} (coefficients : Fin m → ℝ) (profile : Profiles m s) :
    Profiles m s :=
  fun i a => coefficients i * profile i a

def normalize {m s : ℕ} (coefficients : Fin m → ℝ) (profile : Profiles m s) :
    Profiles m s :=
  fun i a => profile i a / coefficients i

def productScale {m : ℕ} (weights : Weights m) (coefficients : Fin m → ℝ) : ℝ :=
  ∏ i, coefficients i ^ weights i

def attachLikelihood {m s : ℕ} (weights : Weights m) (rootPrior : Vector s) (edge : Kernel s)
    (outgroup : Signature m s) (profile : Profiles m s) (scale : ℝ) : ℝ :=
  scale * ∏ i, (∑ a ∈ outgroup i, rootPrior a * transfer edge (profile i) a) ^ weights i

noncomputable def cutAt {T : Type} [DecidableEq T] (pool : Finset T)
    (value : T → ℝ) (cutoff : ℝ) : Finset T := by
  classical
  exact pool.filter (fun a => value a ≤ cutoff)

def goodCap {T : Type} [DecidableEq T] (all kept : Finset T) (value : T → ℝ)
    (width : ℕ) : Prop :=
  kept ⊆ all ∧ ∀ a ∈ all, a ∉ kept → width ≤ (cutAt kept value (value a)).card

noncomputable def distinctQualified {P T : Type} [DecidableEq P] [DecidableEq T]
    (realizations : Finset P) (topology : P → T) (cost : P → ℝ) (cutoff : ℝ) : Finset T :=
  (cutAt realizations cost cutoff).image topology

end

end CharacterJoinsChallenge
