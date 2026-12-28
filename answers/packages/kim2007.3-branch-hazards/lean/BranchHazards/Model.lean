import Mathlib

namespace BranchHazards

open scoped BigOperators

structure Trial where
  time : ℝ
  success : ℕ
  failure : ℕ

inductive Action where
  | matchResidue
  | deleteBlock (length : ℕ)
  | terminal
  deriving DecidableEq

structure Widget where
  inserted : ℕ
  action : Action

def insSuccess (ws : List Widget) : ℕ := (ws.filter fun w => decide (0 < w.inserted)).length

def delSuccess (ws : List Widget) : ℕ :=
  (ws.filter fun w => match w.action with | .deleteBlock _ => true | _ => false).length

def delTrials (ws : List Widget) : ℕ :=
  (ws.filter fun w => decide (w.action ≠ .terminal)).length

def insertionCounts (time : ℝ) (ws : List Widget) : Trial :=
  ⟨time, insSuccess ws, ws.length - insSuccess ws⟩

def deletionCounts (time : ℝ) (ws : List Widget) : Trial :=
  ⟨time, delSuccess ws, delTrials ws - delSuccess ws⟩

noncomputable def survival (c t : ℝ) : ℝ := Real.exp (-c*t)
noncomputable def eventProbability (c t : ℝ) : ℝ := 1 - survival c t

noncomputable def trialLikelihood (c : ℝ) (a : Trial) : ℝ :=
  (eventProbability c a.time)^a.success * (survival c a.time)^a.failure

noncomputable def decision (p : ℝ) (h : Bool) : ℝ := if h then p else 1 - p

noncomputable def widgetLikelihood (cI cD t : ℝ) (w : Widget) : ℝ :=
  decision (eventProbability cI t) (decide (0 < w.inserted)) *
    (match w.action with
    | .terminal => 1
    | .matchResidue => decision (eventProbability cD t) false
    | .deleteBlock _ => decision (eventProbability cD t) true)

def Feasible (rows : List Trial) : Prop :=
  ∀ a ∈ rows, 0 ≤ a.time ∧ (a.time = 0 → a.success = 0)

noncomputable def successes (rows : List Trial) : ℝ :=
  (rows.map fun a => if 0 < a.time then (a.success : ℝ) else 0).sum

noncomputable def failureExposure (rows : List Trial) : ℝ :=
  (rows.map fun a => (a.failure : ℝ) * a.time).sum

noncomputable def totalExposure (rows : List Trial) : ℝ :=
  (rows.map fun a => ((a.success + a.failure : ℕ) : ℝ) * a.time).sum

noncomputable def logLikelihood (rows : List Trial) (c : ℝ) : ℝ :=
  (rows.map fun a => if 0 < a.time then
    (a.success : ℝ) * Real.log (eventProbability c a.time) else 0).sum -
      c * failureExposure rows

noncomputable def score (rows : List Trial) (c : ℝ) : ℝ :=
  (rows.map fun a => if 0 < a.time then
    (a.success : ℝ) * a.time / (Real.exp (c*a.time) - 1) else 0).sum -
      failureExposure rows

noncomputable def birthPGF (u z : ℝ) : ℝ := u*z / (1 - (1-u)*z)

def fixedPGF (p G : ℝ → ℝ) (t z : ℝ) : ℝ := z * (1 - p t + p t * G z)

def birthKernel (u : ℚ) (n m : ℕ) : ℚ :=
  if n ≤ m then (m.choose n : ℚ) * u^(n+1) * (1-u)^(m-n) else 0

def deathKernel (u : ℚ) (n m : ℕ) : ℚ :=
  if m ≤ n then (n.choose m : ℚ) * u^m * (1-u)^(n-m) else 0

end BranchHazards
