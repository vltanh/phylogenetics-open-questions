import Mathlib

noncomputable section

set_option autoImplicit false

namespace ConsensusConservation

open scoped BigOperators

/-- A finite product law represents independent blocks after any conditioning. -/
noncomputable def productMass {B X : Type} [Fintype B] [DecidableEq B] [Fintype X]
    (law : B → X → ℝ) (event : (B → X) → Prop) : ℝ := by
  classical
  exact ∑ sample, if event sample then (∏ b, law b (sample b)) else 0

def weightedSupport {B P X : Type} [Fintype B] (weight : B → ℝ)
    (observed : B → X → P → ℝ) (sample : B → X) (p : P) : ℝ :=
  ∑ b, weight b * observed b (sample b) p

def meanSupport {B P X : Type} [Fintype B] [Fintype X]
    (weight : B → ℝ) (law : B → X → ℝ) (observed : B → X → P → ℝ) (p : P) : ℝ :=
  ∑ b, weight b * ∑ x, law b x * observed b x p

def profileScore {P : Type} (support : P → ℝ) (alpha : ℝ) (S : Finset P) : ℝ :=
  ∑ p ∈ S, support p - alpha

def profileGap {P : Type} (support : P → ℝ) (target competitor : Finset P) : ℝ :=
  profileScore support 0 target - profileScore support 0 competitor

def profileDifference {P : Type} [DecidableEq P] (target competitor : Finset P) : ℕ :=
  (target \ competitor).card + (competitor \ target).card

abbrev SequenceType := Fin 4

def predictsTrue (x : SequenceType) : Bool := decide (x.val < 2)

def reset {X : Type} [DecidableEq X] (pi : X → ℝ) (p : ℝ) (s t : X) : ℝ :=
  p * (if s = t then 1 else 0) + (1 - p) * pi t

def uniformTypes (_ : SequenceType) : ℝ := 1 / 4

def equalityTable {B Y : Type} [DecidableEq Y] (data : B → Y) (i j : B) : Bool :=
  decide (data i = data j)

def binomialWeight (n k : ℕ) (p : ℝ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

def majority (n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (if 2 * k > n then 1 else if 2 * k = n then 1 / 2 else 0) * binomialWeight n k p

def conditionalMean {X : Type} [Fintype X] [DecidableEq X] (pi score : X → ℝ)
    (retention : ℝ) (s : X) : ℝ :=
  ∑ x, reset pi retention s x * score x

end ConsensusConservation
