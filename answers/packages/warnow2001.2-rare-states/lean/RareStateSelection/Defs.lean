module
public import Mathlib
@[expose] public section

namespace RareStateSelection

noncomputable section

abbrev State := Fin 4

def replace (epsilon : ℝ) (state : State) : ℝ :=
  if state = 0 then 1 - epsilon else epsilon / 3

def equalInput (theta : ℝ) (pi : State → ℝ) : Matrix State State ℝ :=
  fun parent child => (if parent = child then theta else 0) + (1 - theta) * pi child

inductive Branch (X : Type) where
  | leaf (taxon : X)
  | fork (left right : Branch X)

open Branch

structure Tree (X : Type) where
  first : Branch X
  second : Branch X
  third : Branch X

def branchWeight {X : Type} (theta : ℝ) (pi : State → ℝ) (tipColors : X → State) :
    Branch X → State → ℝ
  | leaf x, parent => equalInput theta pi parent (tipColors x)
  | fork left right, parent =>
    ∑ state, equalInput theta pi parent state *
      branchWeight theta pi tipColors left state * branchWeight theta pi tipColors right state

def siteLaw {X : Type} (theta : ℝ) (pi : State → ℝ) (T : Tree X) (tipColors : X → State) : ℝ :=
  (∑ state, branchWeight theta pi tipColors T.first state *
    branchWeight theta pi tipColors T.second state *
    branchWeight theta pi tipColors T.third state) / 4

abbrev SpineLabel (m : ℕ) := Fin 4 ⊕ (Fin (m - 1) ⊕ Bool)

def tailBranch {m : ℕ} (alternative : Bool) : Branch (SpineLabel m) :=
  if alternative then fork (fork (leaf (.inl 0)) (leaf (.inl 2)))
      (fork (leaf (.inl 1)) (leaf (.inl 3)))
  else fork (fork (leaf (.inl 0)) (leaf (.inl 1))) (fork (leaf (.inl 2)) (leaf (.inl 3)))

def withStem {m : ℕ} (alternative : Bool) : List (Fin (m - 1)) → Branch (SpineLabel m)
  | [] => tailBranch alternative
  | head :: rest => fork (leaf (.inr (.inl head))) (withStem alternative rest)

def spine (m : ℕ) (alternative : Bool) : Tree (SpineLabel m) :=
  ⟨leaf (.inr (.inr false)), leaf (.inr (.inr true)),
    withStem alternative (List.finRange (m - 1))⟩

def experiment (m : ℕ) (theta epsilon : ℝ) (alternative : Bool) :
    (SpineLabel m → State) → ℝ :=
  siteLaw theta (replace epsilon) (spine m alternative)

def iidLaw {Ω : Type} (P : Ω → ℝ) {k : ℕ} (patterns : Fin k → Ω) : ℝ :=
  ∏ i, P (patterns i)

def tv {Ω : Type} [Fintype Ω] (P Q : Ω → ℝ) : ℝ :=
  (∑ i, |P i - Q i|) / 2

def squaredHellinger {Ω : Type} [Fintype Ω] (P Q : Ω → ℝ) : ℝ :=
  ∑ i, (Real.sqrt (P i) - Real.sqrt (Q i)) ^ 2

def rareBound (m : ℕ) (theta epsilon : ℝ) : ℝ :=
  (3 / 4 : ℝ) * theta ^ m + (1 + 12 * (1 - theta)) * epsilon

def eventMass {Ω : Type} (P : Ω → ℝ) (event : Finset Ω) : ℝ :=
  ∑ x ∈ event, P x

def probabilityVector {Ω : Type} [Fintype Ω] (P : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

def covariance {Ω : Type} [DecidableEq Ω]
    (P : Ω → ℝ) (events : Fin 4 → Finset Ω) (i j : Fin 4) : ℝ :=
  eventMass P (events i ∩ events j) - eventMass P (events i) * eventMass P (events j)

def likelihoodTail {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Ω → ℝ) (fits : Set (Ω → ℝ)) (k : ℕ) (crossing : ℝ) : ℝ := by
  classical
  exact ∑ x : Fin k → Ω,
    if ∃ Q ∈ fits, crossing * iidLaw P x ≤ iidLaw Q x then iidLaw P x else 0

end
end RareStateSelection
