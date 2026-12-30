import Mathlib

/-! Draft definitions for the finite-set search and rank-compression lemmas in
docs/paper.tex. No compilation has been performed. -/
namespace BreakpointCenter

variable {α : Type*} [DecidableEq α]

def dist (I C : Finset α) : ℕ := (I \ C).card

def IsCenter (inputs : Finset (Finset α)) (d : ℕ) (C : Finset α) : Prop :=
  ∀ I ∈ inputs, dist I C ≤ d

structure Local (R : Finset α) (d : ℕ) (legal : Finset α → Prop)
    (D A C : Finset α) : Prop where
  valid : legal C
  cutBound : (R \ C).card ≤ d
  addBound : (C \ R).card ≤ d
  cutForced : D ⊆ R \ C
  addForced : A ⊆ C \ R

structure Oracle (R : Finset α) (d : ℕ) (legal : Finset α → Prop) where
  pick : Finset α → Finset α → Option (Finset α)
  sound : ∀ {D A C}, pick D A = some C → Local R d legal D A C
  minimum : ∀ {D A T}, Local R d legal D A T →
    ∃ C, pick D A = some C ∧ (R \ C).card ≤ (R \ T).card

structure Violator (inputs : Finset (Finset α)) (d : ℕ) where
  pick : Finset α → Option (Finset α)
  good : ∀ {C}, pick C = none → IsCenter inputs d C
  bad : ∀ {C I}, pick C = some I → I ∈ inputs ∧ d < dist I C

/-- Success of the actual branching rule with at most fuel further edits.
    V chooses a single violating input; the relation branches only on its edits. -/
inductive Accepted (R : Finset α) (d : ℕ) (legal : Finset α → Prop)
    (inputs : Finset (Finset α)) (O : Oracle R d legal)
    (V : Violator inputs d) : ℕ → Finset α → Finset α → Prop where
  | done {fuel D A C} : O.pick D A = some C → V.pick C = none →
      Accepted R d legal inputs O V fuel D A
  | cut {fuel D A C I e} : O.pick D A = some C → V.pick C = some I →
      e ∈ (R \ I) \ (R \ C) →
      Accepted R d legal inputs O V fuel (insert e D) A →
      Accepted R d legal inputs O V (fuel+1) D A
  | add {fuel D A C I e} : O.pick D A = some C → V.pick C = some I →
      e ∈ (I \ R) \ (C \ R) →
      Accepted R d legal inputs O V fuel D (insert e A) →
      Accepted R d legal inputs O V (fuel+1) D A

/-- Leftmost rank assignment: restart at a selected marker; otherwise advance. -/
def greedy (S : Finset ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => if f 0 ∈ S then f 0 else 0
  | i+1 => if f (i+1) ∈ S then f (i+1) else greedy S f i + 1

def Representative (S : Finset ℕ) (d j : ℕ) : Prop :=
  ∃ a ∈ insert 0 S, ∃ b ≤ d, j = a+b

abbrev Port := ℕ × Bool
abbrev Edge := Finset Port
abbrev Pattern := Finset Edge

def mapPort (f : ℕ → ℕ) (p : Port) : Port := (f p.1,p.2)

def decode (f : ℕ → ℕ) (P : Pattern) : Finset Edge :=
  P.image (fun e => e.image (mapPort f))

end BreakpointCenter
