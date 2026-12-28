import Mathlib

open scoped BigOperators

namespace QuartetFeedback

inductive Split
  | ab_cd | ac_bd | ad_bc
  deriving DecidableEq, Fintype, Repr

abbrev Character := Fin 4 → Bool

def leftCherry : Split → Fin 4 × Fin 4
  | .ab_cd => (0, 1)
  | .ac_bd => (0, 2)
  | .ad_bc => (0, 3)

def rightCherry : Split → Fin 4 × Fin 4
  | .ab_cd => (2, 3)
  | .ac_bd => (1, 3)
  | .ad_bc => (1, 2)

def isInformativeFor (x : Character) (s : Split) : Bool :=
  let l := leftCherry s
  let r := rightCherry s
  x l.1 == x l.2 && x r.1 == x r.2 && x l.1 != x r.1

def classify (x : Character) : Option Split :=
  if isInformativeFor x .ab_cd then some .ab_cd
  else if isInformativeFor x .ac_bd then some .ac_bd
  else if isInformativeFor x .ad_bc then some .ad_bc
  else none

def constantPattern (x : Character) : Bool :=
  x 0 == x 1 && x 0 == x 2 && x 0 == x 3

def change (x y : Bool) : ℕ := if x == y then 0 else 1

def assignmentCost (s : Split) (x : Character) (u v : Bool) : ℕ :=
  let l := leftCherry s
  let r := rightCherry s
  change u (x l.1) + change u (x l.2) + change u v +
    change v (x r.1) + change v (x r.2)

def fitchCost (s : Split) (x : Character) : ℕ :=
  min (min (assignmentCost s x false false) (assignmentCost s x false true))
    (min (assignmentCost s x true false) (assignmentCost s x true true))

def classCount (xs : List Character) (s : Split) : ℕ :=
  (xs.filter fun x => classify x == some s).length

noncomputable def weight (t : Split) (a b : ℝ) (x : Character) : ℝ :=
  match classify x with
  | none => 1
  | some s => if s = t then a else b

noncomputable def weightedLoss (xs : List Character) (t s : Split) (a b : ℝ) : ℝ :=
  (xs.map fun x => weight t a b x * fitchCost s x).sum

noncomputable def reward (counts : Split → ℕ) (t s : Split) (a b : ℝ) : ℝ :=
  (if s = t then a else b) * counts s

def IsMaximizer (counts : Split → ℕ) (t s : Split) (a b : ℝ) : Prop :=
  ∀ r : Split, reward counts t r a b ≤ reward counts t s a b

def AllowedUpdate (counts : Split → ℕ) (t s : Split) (a b : ℝ) : Prop :=
  IsMaximizer counts t s a b ∧ (IsMaximizer counts t t a b → s = t)

abbrev ValidationWord (n : ℕ) := Fin n → Option Split

noncomputable def wordMass {n : ℕ} (p : Option Split → ℝ) (x : ValidationWord n) : ℝ :=
  ∏ i : Fin n, p (x i)

def observedCount {n : ℕ} (x : ValidationWord n) (s : Split) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = some s).card

noncomputable def fairTail (m k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (m + 1), if k ≤ j then (Nat.choose m j : ℝ) else 0) /
    (2 : ℝ)^m

def Certifies {n : ℕ} (x : ValidationWord n) (t : Split) (alpha : ℝ) : Prop :=
  ∀ s : Split, s ≠ t →
    fairTail (observedCount x t + observedCount x s) (observedCount x t) ≤ alpha

def FailsPreference (p : Option Split → ℝ) (t : Split) : Prop :=
  ∃ s : Split, s ≠ t ∧ p (some t) ≤ p (some s)

noncomputable def certificateMass (n : ℕ) (p : Option Split → ℝ)
    (t : Split) (alpha : ℝ) : ℝ := by
  classical
  exact ∑ x : ValidationWord n, if Certifies x t alpha then wordMass p x else 0

noncomputable def trainingErrorMass {H : Type*} [Fintype H] (n : ℕ)
    (p : Option Split → ℝ) (training : H → ℝ) (choose : H → Split) (alpha : ℝ) : ℝ := by
  classical
  exact ∑ h : H, if FailsPreference p (choose h)
    then training h * certificateMass n p (choose h) alpha else 0

noncomputable def flipMass (q : ℝ) (flip : Bool) : ℝ :=
  if flip then q else 1 - q

def leafStates (t : Split) (root internal : Bool) (pendant : Character) : Character :=
  fun i =>
    let l := leftCherry t
    let ancestor := if i = l.1 ∨ i = l.2 then root else root != internal
    ancestor != pendant i

noncomputable def cfnClassMass (t s : Split) (q u : ℝ) : ℝ := by
  classical
  exact ∑ r : Bool, ∑ e : Bool, ∑ f : Character,
    if classify (leafStates t r e f) = some s
    then (1 / 2 : ℝ) * flipMass u e * ∏ i : Fin 4, flipMass q (f i)
    else 0

end QuartetFeedback
