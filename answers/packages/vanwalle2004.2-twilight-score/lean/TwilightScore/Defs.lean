import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace TwilightScore
open scoped BigOperators

abbrev Edge := ℕ × ℕ
abbrev Prediction (P : ℕ) := Fin P → Finset Edge
abbrev Moments := Edge → ℚ

structure Scenario (P : ℕ) where
  probability : ℚ
  eligible : Fin P → Bool
  reference : Fin P → Finset Edge

def share (k : ℕ) : ℚ := 1 / (k : ℚ)

def denominator {P : ℕ} (R : Scenario P) : ℕ :=
  ∑ p, if R.eligible p then (R.reference p).card else 0

def developer {P : ℕ} (R : Scenario P) (A : Prediction P) : ℚ :=
  (∑ p, if R.eligible p then ((A p ∩ R.reference p).card : ℚ) else 0) /
    denominator R

def modeler {P : ℕ} (R : Scenario P) (A : Prediction P) : ℚ :=
  (∑ p, if R.eligible p then (R.reference p).card * share (A p).card *
     ((A p ∩ R.reference p).card : ℚ) else 0) / denominator R

def devMoment {P : ℕ} (scenarios : List (Scenario P)) (p : Fin P) : Moments := fun e =>
  (scenarios.map (fun R => if R.eligible p ∧ e ∈ R.reference p
    then R.probability / denominator R else 0)).sum

def modMoment {P : ℕ} (scenarios : List (Scenario P)) (p : Fin P) : Moments := fun e =>
  (scenarios.map (fun R => if R.eligible p ∧ e ∈ R.reference p
    then R.probability * (R.reference p).card / denominator R else 0)).sum

def utility (lambda : ℚ) (a b : Moments) (A : Finset Edge) : ℚ :=
  ∑ e ∈ A, (a e + lambda * share A.card * b e)

def before (e f : Edge) : Prop := e.1 < f.1 ∧ e.2 < f.2

def IsChain (C : Finset Edge) : Prop :=
  ∀ e ∈ C, ∀ f ∈ C, e ≠ f → before e f ∨ before f e

noncomputable def EndChains (candidates : Finset Edge) (k : ℕ) (e : Edge) :
    Finset (Finset Edge) := by
  classical
  exact candidates.powerset.filter (fun C =>
    IsChain C ∧ C.card = k ∧ e ∈ C ∧ ∀ f ∈ C, f ≠ e → before f e)

noncomputable def bestEnd (candidates : Finset Edge) (w : Moments) (k : ℕ)
    (e : Edge) : WithBot ℚ :=
  (EndChains candidates k e).sup (fun C => (((∑ f ∈ C, w f) : ℚ) : WithBot ℚ))

noncomputable def predecessors (E : Finset Edge) (e : Edge) : Finset Edge := by
  classical
  exact E.filter (fun f => before f e)

structure Interval where
  lo : ℚ
  hi : ℚ

def Interval.Valid (X : Interval) : Prop := 0 ≤ X.lo ∧ X.lo ≤ X.hi ∧ X.hi ≤ 1

def inBox (X : Edge → Interval) (a : Moments) : Prop :=
  ∀ e, (X e).lo ≤ a e ∧ a e ≤ (X e).hi

def worst (c : ℚ) (X : Interval) : ℚ := c * if 0 ≤ c then X.lo else X.hi

def lowerGain (E : Finset Edge) (X Y : Edge → Interval) (lambda : ℚ)
    (B A : Finset Edge) : ℚ :=
  ∑ e ∈ E,
    (worst ((if e ∈ A then 1 else 0) - (if e ∈ B then 1 else 0)) (X e) +
    lambda * worst ((if e ∈ A then share A.card else 0) -
                       (if e ∈ B then share B.card else 0)) (Y e))

def constant (X Y : Edge → Interval) (lambda : ℚ) (B : Finset Edge) : ℚ :=
  -(∑ e ∈ B, ((X e).hi + lambda * share B.card * (Y e).hi))

def robustWeight (X Y : Edge → Interval) (lambda : ℚ) (B : Finset Edge)
    (k : ℕ) (e : Edge) : ℚ :=
  if e ∈ B then (X e).hi + lambda *
    (share B.card * (Y e).hi + worst (share k - share B.card) (Y e))
  else (X e).lo + lambda * share k * (Y e).lo

end TwilightScore
-- END SHARED DEFINITIONS
