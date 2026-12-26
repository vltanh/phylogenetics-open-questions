import Mathlib

noncomputable section

set_option autoImplicit false

namespace GraftLift

abbrev Law (X : Type) := X → ℝ

def Positive {X : Type} (p : Law X) : Prop := ∀ x, 0 < p x

noncomputable def IsLaw {X : Type} [Fintype X] (p : Law X) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

noncomputable def score {X : Type} [Fintype X] (D Q : Law X) : ℝ :=
  ∑ x, D x * Real.log (Q x)

noncomputable def kl {X : Type} [Fintype X] (D Q : Law X) : ℝ :=
  ∑ x, D x * Real.log (D x / Q x)

noncomputable def marginal {X Y : Type} [Fintype Y] (D : Law (X × Y)) : Law X :=
  fun x => ∑ y, D (x, y)

noncomputable def conditional {X Y : Type} [Fintype Y] (D : Law (X × Y)) (x : X) :
    Law Y :=
  fun y => D (x, y) / marginal D x

def attach {X Y : Type} (q : Law X) (K : X → Law Y) : Law (X × Y) :=
  fun z => q z.1 * K z.1 z.2

noncomputable def conditionalEntropy {X Y : Type} [Fintype X] [Fintype Y]
    (D : Law (X × Y)) : ℝ :=
  - ∑ z, D z * Real.log (conditional D z.1 z.2)

noncomputable def conditionalLoss {X Y : Type} [Fintype X] [Fintype Y]
    (D : Law (X × Y)) (K : X → Law Y) : ℝ :=
  ∑ x, marginal D x * kl (conditional D x) (K x)

def bsc (p : ℝ) (input output : Bool) : ℝ :=
  if input = output then 1 - p else p

noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

noncomputable def flipCost (p : ℝ) : ℝ :=
  (1 - 2 * p) * Real.log ((1 - p) / p)

abbrev Packet {m : ℕ} (Y : Fin m → Type) := (j : Fin m) → Y j

abbrev Channels {m : ℕ} (Y : Fin m → Type) := (j : Fin m) → Bool → Law (Y j)

def uniformOutput {m : ℕ} {Y : Fin m → Type} (M : Channels Y) (j : Fin m) :
    Law (Y j) :=
  fun y => (M j false y + M j true y) / 2

def throughStem {m : ℕ} {Y : Fin m → Type} (M : Channels Y) (j : Fin m)
    (p : ℝ) (input : Bool) : Law (Y j) :=
  fun y => bsc p input false * M j false y + bsc p input true * M j true y

noncomputable def latentData {X W : Type} [Fintype W] [DecidableEq X]
    {m : ℕ} {Y : Fin m → Type} (weight : Law W) (core : W → X)
    (component : W → Bool) (spin : W → Fin m → Bool) (p : Bool → Fin m → ℝ)
    (M : Channels Y) : Law (X × Packet Y) :=
  fun z => ∑ w, if core w = z.1 then
    weight w * ∏ j, throughStem M j (p (component w) j) (spin w j) (z.2 j)
    else 0

noncomputable def independentGraft {m : ℕ} {Y : Fin m → Type} (M : Channels Y) :
    Law (Packet Y) :=
  fun y => ∏ j, uniformOutput M j (y j)

noncomputable def anchoredGraft {X : Type} {m : ℕ} {Y : Fin m → Type}
    (M : Channels Y) (r : Fin m → ℝ) (anchor : X → Fin m → Bool) :
    X → Law (Packet Y) :=
  fun x y => ∏ j, throughStem M j (r j) (anchor x j) (y j)

noncomputable def weakBudget {m : ℕ} (p : Bool → Fin m → ℝ) : ℝ :=
  ∑ j, ((Real.log 2 - binaryEntropy (p false j)) +
        (Real.log 2 - binaryEntropy (p true j))) / 2

noncomputable def squareBudget {m : ℕ} (p : Bool → Fin m → ℝ) : ℝ :=
  ∑ j, ((1 - 2 * p false j)^2 + (1 - 2 * p true j)^2) / 2

noncomputable def disagreement {X W : Type} [Fintype W]
    {m : ℕ} (weight : Law W) (core : W → X) (component : W → Bool)
    (spin : W → Fin m → Bool) (anchor : X → Fin m → Bool)
    (i : Bool) (j : Fin m) : ℝ :=
  2 * ∑ w, if component w = i ∧ spin w j ≠ anchor (core w) j then weight w else 0

noncomputable def tipBudget {X W : Type} [Fintype W]
    {m : ℕ} (weight : Law W) (core : W → X) (component : W → Bool)
    (spin : W → Fin m → Bool) (anchor : X → Fin m → Bool)
    (r : Fin m → ℝ) : ℝ :=
  ∑ j, ((disagreement weight core component spin anchor false j +
         disagreement weight core component spin anchor true j) / 2) * flipCost (r j)

def fidelity (p : ℝ) : ℝ := 1 - 2 * p

noncomputable def pathFlip (ps : List ℝ) : ℝ :=
  (1 - (ps.map fidelity).prod) / 2

end GraftLift
