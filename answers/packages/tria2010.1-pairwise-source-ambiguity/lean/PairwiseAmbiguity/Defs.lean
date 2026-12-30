module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.DeriveFintype

open scoped BigOperators

set_option autoImplicit false

@[expose] public section

namespace PairwiseAmbiguity

inductive Split where
  | ab_cd
  | ac_bd
  | ad_bc
  deriving DecidableEq, Fintype

abbrev PairVector := Fin 6 → ℝ

def leftTaxon (k : Fin 6) : Fin 4 :=
  match k.val with
  | 0 | 1 | 2 => 0
  | 3 | 4 => 1
  | _ => 2

def rightTaxon (k : Fin 6) : Fin 4 :=
  match k.val with
  | 0 => 1
  | 1 | 3 => 2
  | _ => 3

def leftSide (s : Split) (i : Fin 4) : Bool :=
  match s with
  | .ab_cd => decide (i.val ≤ 1)
  | .ac_bd => decide (i.val = 0 ∨ i.val = 2)
  | .ad_bc => decide (i.val = 0 ∨ i.val = 3)

def Positive (a : Fin 4 → ℝ) (b : ℝ) : Prop :=
  (∀ i, 0 < a i ∧ a i < 1) ∧ 0 < b ∧ b < 1

noncomputable def fidelity (s : Split) (a : Fin 4 → ℝ) (b : ℝ) : PairVector :=
  fun k =>
    let i := leftTaxon k
    let j := rightTaxon k
    a i * a j * (if leftSide s i = leftSide s j then 1 else b)

noncomputable def mix (w : ℝ) (r u : PairVector) : PairVector :=
  fun k => (1-w)*r k + w*u k

def Image (s : Split) (r : PairVector) : Prop :=
  ∃ a b, Positive a b ∧ fidelity s a b = r

noncomputable def slack (r : PairVector) : ℝ :=
  let small := min (min (r 0) (r 1)) (min (r 2) (min (r 3) (min (r 4) (r 5))))
  min small
    (min (r 3 - r 0*r 1)
      (min (r 1 - r 0*r 3)
        (min (r 2 - r 5*r 1)
          (min (r 1 - r 5*r 2) (r 0*r 5 - r 1*r 4)))))

noncomputable def hammingGap (scale : ℝ) (a : Fin 4 → ℝ) (b : ℝ) : ℝ :=
  scale * (b*(a 0*a 2 + a 1*a 3) - (a 0*a 1 + a 2*a 3))

noncomputable def fourth (a : Fin 4 → ℝ) : ℝ := ∏ i, a i

noncomputable def correction (r : PairVector) : PairVector := fun k => -Real.log (r k)

def ThreeSumsDistinct (d : PairVector) : Prop :=
  d 0+d 5 ≠ d 1+d 4 ∧ d 0+d 5 ≠ d 2+d 3 ∧ d 1+d 4 ≠ d 2+d 3

/-- A two-component NNI has fixed paths within the four attached blocks.
    The matrix gives its attachment fidelity in the two block coordinates. -/
noncomputable def graft {X : Type} (arm : X → Fin 4) (path : X → ℝ)
    (within : X → X → ℝ) (attachment : Fin 4 → Fin 4 → ℝ) (i j : X) : ℝ :=
  if arm i = arm j then within i j else path i * attachment (arm i) (arm j) * path j

abbrev Site (X Q : Type) := X → Q

def FullLaw {X Q : Type} [Fintype X] [DecidableEq X] [Fintype Q] (law : Site X Q → ℝ) : Prop :=
  (∀ pattern, 0 < law pattern) ∧ ∑ pattern, law pattern = 1

noncomputable def means {X Q : Type} [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q]
    (law : Site X Q → ℝ) (i j : X) : ℝ :=
  ∑ pattern : Site X Q, if pattern i = pattern j then 0 else law pattern

def aggregate {m : ℕ} {X Q : Type} [DecidableEq Q] (sample : Fin m → Site X Q)
    (i j : X) : ℕ :=
  ∑ t, if sample t i = sample t j then 0 else 1

noncomputable def testingError {m : ℕ} {X Q : Type} [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q]
    (p q : Site X Q → ℝ) (test : (X → X → ℕ) → ℝ) : ℝ :=
  ∑ sample : Fin m → Site X Q,
    ((∏ t, p (sample t)) * test (aggregate sample) +
      (∏ t, q (sample t)) * (1-test (aggregate sample)))

end PairwiseAmbiguity
