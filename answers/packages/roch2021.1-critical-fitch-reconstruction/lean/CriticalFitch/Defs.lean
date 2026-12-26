import Mathlib

/-! Definitions shared verbatim with the independent problem specification. -/

-- BEGIN SHARED DEFINITIONS
namespace CriticalFitch

open scoped BigOperators

noncomputable section

/-- Finite full rooted binary trees encode all finite complete prefix cutsets. -/
inductive Cut where
  | leaf : Cut
  | fork : Cut → Cut → Cut
  deriving DecidableEq

structure Message where
  d : ℝ
  u : ℝ

def leafMessage : Message := ⟨1, 1⟩

def combine (θ : ℝ) (a b : Message) : Message :=
  ⟨θ / 6 * ((4 - b.u) * a.d + (4 - a.u) * b.d),
   (3 / 2 : ℝ) * θ ^ 2 * a.d * b.d - a.u * b.u / 2⟩

def InTriangle (a : Message) : Prop :=
  0 ≤ a.u ∧ a.u ≤ a.d ∧ 3 * a.d ≤ 2 + a.u

def message (θ : ℕ → ℝ) (n : ℕ) : Cut → Message
  | .leaf => leafMessage
  | .fork l r => combine (θ n) (message θ (n + 1) l) (message θ (n + 1) r)

/-- 0 = correct singleton, 1 = wrong singleton, 2 = both states. -/
abbrev Outcome := Fin 3

def flip (i : Outcome) : Outcome :=
  if i = 0 then 1 else if i = 1 then 0 else 2

/-- Intersection when nonempty, union otherwise, for the three Fitch sets. -/
def fitch (i j : Outcome) : Outcome :=
  if i = 2 then j else if j = 2 then i else if i = j then i else 2

def lawOfMessage (a : Message) : Outcome → ℝ :=
  ![(2 + a.u + 3 * a.d) / 6, (2 + a.u - 3 * a.d) / 6, (1 - a.u) / 3]

def leafLaw : Outcome → ℝ := ![1, 0, 0]

/-- The binary symmetric edge channel, in coordinates relative to the parent state. -/
def channel (θ : ℝ) (P : Outcome → ℝ) (i : Outcome) : ℝ :=
  ((1 + θ) / 2) * P i + ((1 - θ) / 2) * P (flip i)

/-- Conditional independence of the two child subtrees, followed by the actual Fitch rule. -/
def joinLaw (θ : ℝ) (P Q : Outcome → ℝ) (k : Outcome) : ℝ :=
  ∑ i : Outcome, ∑ j : Outcome,
    if fitch i j = k then channel θ P i * channel θ Q j else 0

def law (θ : ℕ → ℝ) (n : ℕ) : Cut → Outcome → ℝ
  | .leaf => leafLaw
  | .fork l r => joinLaw (θ n) (law θ (n + 1) l) (law θ (n + 1) r)

/-- Uniform tie-breaking on the two-state Fitch set. -/
def accuracy (θ : ℕ → ℝ) (n : ℕ) (t : Cut) : ℝ :=
  law θ n t 0 + law θ n t 2 / 2

def Barrier (θ δ : ℕ → ℝ) : Prop :=
  (∀ n, (3 / 4 : ℝ) ≤ θ n ∧ θ n ≤ 1) ∧
  (∀ n, 0 ≤ δ n ∧ δ n ≤ 1) ∧
  ∀ n, δ n ≤ θ n / 3 * δ (n + 1) * (4 - δ (n + 1))

def criticalTheta (n : ℕ) : ℝ :=
  3 * ((n : ℝ) + 5) ^ 2 / (((n : ℝ) + 4) * (4 * (n : ℝ) + 19))

def criticalDelta (n : ℕ) : ℝ := 1 / ((n : ℝ) + 4)

def substitutionProbability (n : ℕ) : ℝ := (1 - criticalTheta n) / 2

def familyDelta (a n : ℕ) : ℝ :=
  ((a : ℝ) - 3) / ((n : ℝ) + (a : ℝ))

def familyTheta (a n : ℕ) : ℝ :=
  3 * ((n : ℝ) + (a : ℝ) + 1) ^ 2 /
    (((n : ℝ) + (a : ℝ)) * (4 * ((n : ℝ) + (a : ℝ)) + 7 - (a : ℝ)))

def cutMass (θ : ℕ → ℝ) (κ : ℝ) (n : ℕ) : Cut → ℝ
  | .leaf => 1
  | .fork l r => θ n / κ * (cutMass θ κ (n + 1) l + cutMass θ κ (n + 1) r)

def PositiveCutBound (θ : ℕ → ℝ) (κ : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : Cut, ε ≤ cutMass θ κ 0 t

def levelCut : ℕ → Cut
  | 0 => .leaf
  | n + 1 => .fork (levelCut n) (levelCut n)

def levelMass (θ : ℕ → ℝ) (κ : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (2 * θ n / κ) * levelMass θ κ (n + 1) k

end
end CriticalFitch
-- END SHARED DEFINITIONS
