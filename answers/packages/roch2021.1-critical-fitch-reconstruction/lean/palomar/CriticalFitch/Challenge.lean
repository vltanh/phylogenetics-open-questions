import Mathlib

/-! Independent specification: deliberate holes only in the named targets. -/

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

namespace CriticalFitchChallenge

open CriticalFitch
open scoped BigOperators

theorem fitch_message_identity (θ : ℕ → ℝ) (n : ℕ) (t : Cut) :
    law θ n t = lawOfMessage (message θ n t) ∧
      accuracy θ n t = (1 + (message θ n t).d) / 2 := by
  sorry

theorem fitch_triangle (θ : ℝ) (a b : Message)
    (hlo : (3 / 4 : ℝ) ≤ θ) (hhi : θ ≤ 1)
    (ha : InTriangle a) (hb : InTriangle b) : InTriangle (combine θ a b) := by
  sorry

theorem fitch_scalar_bound (θ δ : ℝ) (a b : Message)
    (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ha : InTriangle a) (hb : InTriangle b) (had : δ ≤ a.d) (hbd : δ ≤ b.d) :
    θ / 3 * δ * (4 - δ) ≤ (combine θ a b).d := by
  sorry

theorem fitch_barrier (θ δ : ℕ → ℝ) (h : Barrier θ δ) (n : ℕ) (t : Cut) :
    InTriangle (message θ n t) ∧
      δ n ≤ (message θ n t).d ∧ (1 + δ n) / 2 ≤ accuracy θ n t := by
  sorry

theorem fitch_distribution (θ δ : ℕ → ℝ) (h : Barrier θ δ) (n : ℕ) (t : Cut) :
    (∀ i, 0 ≤ law θ n t i) ∧ (∑ i, law θ n t i) = 1 := by
  sorry

theorem critical_weights (n : ℕ) :
    (3 / 4 : ℝ) ≤ criticalTheta n ∧ criticalTheta n ≤ 75 / 76 ∧
      (1 / 152 : ℝ) ≤ substitutionProbability n ∧ substitutionProbability n ≤ 1 / 8 ∧
      criticalDelta n = criticalTheta n / 3 * criticalDelta (n + 1) *
        (4 - criticalDelta (n + 1)) := by
  sorry

theorem critical_reconstruction (t : Cut) : (5 / 8 : ℝ) ≤ accuracy criticalTheta 0 t := by
  sorry

theorem critical_cut_mass (n : ℕ) (t : Cut) :
    1 ≤ cutMass criticalTheta (3 / 2) n t := by
  sorry

theorem large_kappa_vanishing (κ ε : ℝ) (hκ : (3 / 2 : ℝ) < κ) (hε : 0 < ε) :
    ∃ k : ℕ, cutMass criticalTheta κ 0 (levelCut k) < ε := by
  sorry

theorem critical_branching :
    IsGreatest {κ : ℝ | 0 < κ ∧ PositiveCutBound criticalTheta κ} (3 / 2) := by
  sorry

theorem critical_counterexample :
    (∀ n, (1 / 152 : ℝ) ≤ substitutionProbability n ∧ substitutionProbability n ≤ 1 / 8) ∧
      IsGreatest {κ : ℝ | 0 < κ ∧ PositiveCutBound criticalTheta κ} (3 / 2) ∧
      ∀ t : Cut, (5 / 8 : ℝ) ≤ accuracy criticalTheta 0 t := by
  sorry

theorem near_perfect_family (a : ℕ) (ha : 4 ≤ a) :
    Barrier (familyTheta a) (familyDelta a) ∧
      (0 < (1 - familyTheta a 0) / 2 ∧
        ∀ n, (1 - familyTheta a 0) / 2 ≤ (1 - familyTheta a n) / 2 ∧
          (1 - familyTheta a n) / 2 ≤ (1 / 8 : ℝ)) ∧
      IsGreatest {κ : ℝ | 0 < κ ∧ PositiveCutBound (familyTheta a) κ} (3 / 2) ∧
      ∀ t : Cut, 1 - 3 / (2 * (a : ℝ)) ≤ accuracy (familyTheta a) 0 t := by
  sorry

theorem critical_arbitrary_accuracy (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℕ, 4 ≤ a ∧
      (0 < (1 - familyTheta a 0) / 2 ∧
        ∀ n, (1 - familyTheta a 0) / 2 ≤ (1 - familyTheta a n) / 2 ∧
          (1 - familyTheta a n) / 2 ≤ (1 / 8 : ℝ)) ∧
      IsGreatest {κ : ℝ | 0 < κ ∧ PositiveCutBound (familyTheta a) κ} (3 / 2) ∧
      ∀ t : Cut, 1 - ε ≤ accuracy (familyTheta a) 0 t := by
  sorry

end CriticalFitchChallenge
