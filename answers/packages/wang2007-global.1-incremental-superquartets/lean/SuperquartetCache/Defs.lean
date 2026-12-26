import Mathlib

/-!
Definitions shared verbatim with the independent Palomar Challenge.
Weights are quartet-local real values, with no dependence on the active set.
The update identity holds without positivity/normalization assumptions; the source
algorithm is its normalized-weight special case.
-/

-- BEGIN SHARED DEFINITIONS
noncomputable section

namespace SuperquartetCache

open scoped BigOperators

abbrev Weight (α : Type*) := Finset α → Finset α → ℝ
abbrev Matrix (α : Type*) := Finset α → ℝ

structure Move (α : Type*) where
  left : α
  right : α
  fresh : α

variable {α : Type*} [DecidableEq α]

def quartets (S : Finset α) : Finset (Finset α) := S.powersetCard 4

def survivors (S : Finset α) (x : Move α) : Finset α :=
  (S.erase x.left).erase x.right

def after (S : Finset α) (x : Move α) : Finset α :=
  insert x.fresh (survivors S x)

def destroyed (S : Finset α) (x : Move α) : Finset (Finset α) :=
  quartets S \ quartets (survivors S x)

def born (S : Finset α) (x : Move α) : Finset (Finset α) :=
  quartets (after S x) \ quartets (survivors S x)

def aggregate (w : Weight α) (S : Finset α) : Matrix α :=
  fun p => ∑ q ∈ quartets S, w q p

def update (w : Weight α) (S : Finset α) (x : Move α) (M : Matrix α) : Matrix α :=
  fun p => M p - (∑ q ∈ destroyed S x, w q p) + (∑ q ∈ born S x, w q p)

def confidence (S : Finset α) (M : Matrix α) (p : Finset α) : ℝ :=
  M p / ((S.card - 2).choose 2 : ℝ)

def IsBest (S : Finset α) (M : Matrix α) (p : Finset α) : Prop :=
  p ∈ S.powersetCard 2 ∧ ∀ r ∈ S.powersetCard 2, M r ≤ M p

abbrev Chooser (α : Type*) := Finset α → Matrix α → Move α

def fullChoices (w : Weight α) (pick : Chooser α) : ℕ → Finset α → List (Move α)
  | 0, _ => []
  | fuel + 1, S =>
      let x := pick S (aggregate w S)
      x :: fullChoices w pick fuel (after S x)

def incrementalChoices (w : Weight α) (pick : Chooser α) :
    ℕ → Finset α → Matrix α → List (Move α)
  | 0, _, _ => []
  | fuel + 1, S, M =>
      let x := pick S M
      x :: incrementalChoices w pick fuel (after S x) (update w S x M)

/-- Number of original full-recomputation calls for n = t + 4. -/
def fullCalls (t : ℕ) : ℕ := ∑ j ∈ Finset.range (t + 1), (j + 4).choose 4

/-- Initial quartet calls plus each new-component quartet, n = t + 4. -/
def birthCalls (t : ℕ) : ℕ :=
  (t + 4).choose 4 + ∑ j ∈ Finset.range t, (j + 3).choose 3

/-- Destroyed quartets at scored transitions, with no update after size four. -/
def deathCalls (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range t, ((j + 4).choose 3 + (j + 3).choose 3)

def recomputeCalls (t : ℕ) : ℕ := birthCalls t + deathCalls t

/-- A uniform, normalized three-split oracle, expressed on complementary pairs. -/
def uniformWeight : Weight α :=
  fun q p => if p ⊆ q ∧ p.card = 2 then 1 / 3 else 0

/-- Positive normalized split weights 2/3, 1/6, 1/6, favoring r | (q \ r). -/
def signal (q r p : Finset α) : ℝ :=
  if p = r ∨ p = q \ r then 2 / 3
  else if p ⊆ q ∧ p.card = 2 then 1 / 6 else 0

/-- Changes the answer on exactly one quartet. -/
def changeOne (q r : Finset α) : Weight α :=
  fun z p => uniformWeight z p + if z = q then signal q r p - uniformWeight q p else 0

/-- Positive three-split weights, represented twice using complementary pairs. -/
def PositiveNormalized (q : Finset α) (v : Matrix α) : Prop :=
  (∀ p ∈ q.powersetCard 2, 0 < v p) ∧
  (∀ p ∈ q.powersetCard 2, v p = v (q \ p)) ∧
  (∑ p ∈ q.powersetCard 2, v p) = 2 ∧
  (∀ p : Finset α, ¬(p ⊆ q ∧ p.card = 2) → v p = 0)

/-- Legal scored transitions; the final size-four merge needs no further matrix update. -/
def LegalRun (U S : Finset α) : List (Move α) → Prop
  | [] => S ⊆ U
  | x :: xs => S ⊆ U ∧ x.left ∈ S ∧ x.right ∈ S ∧ x.left ≠ x.right ∧
      x.fresh ∉ U ∧ LegalRun (insert x.fresh U) (after S x) xs

def actualFullCost (S : Finset α) : List (Move α) → ℕ
  | [] => (quartets S).card
  | x :: xs => (quartets S).card + actualFullCost (after S x) xs

def actualNewCost (S : Finset α) : List (Move α) → ℕ
  | [] => 0
  | x :: xs => (born S x).card + actualNewCost (after S x) xs

def actualCacheCost (S : Finset α) (xs : List (Move α)) : ℕ :=
  (quartets S).card + actualNewCost S xs

def actualDeathCost (S : Finset α) : List (Move α) → ℕ
  | [] => 0
  | x :: xs => (destroyed S x).card + actualDeathCost (after S x) xs

/-- All keys seen after updating by every scored transition. -/
def evolveSeen (K : Finset (Finset α)) (S : Finset α) :
    List (Move α) → Finset (Finset α)
  | [] => K
  | x :: xs => evolveSeen (K ∪ born S x) (after S x) xs

def requiredKeys (S : Finset α) (xs : List (Move α)) : Finset (Finset α) :=
  evolveSeen (quartets S) S xs

def CoversStages (asked : Finset (Finset α)) (S : Finset α) : List (Move α) → Prop
  | [] => quartets S ⊆ asked
  | x :: xs => quartets S ⊆ asked ∧ CoversStages asked (after S x) xs

/-- Information sufficiency of a finite uniform-answer transcript for one decision. -/
def DeterminesDecision (asked : Finset (Finset α)) (S p : Finset α) : Prop :=
  p ∈ S.powersetCard 2 ∧ ∀ w : Weight α,
    (∀ q : Finset α, q.card = 4 → PositiveNormalized q (w q)) →
    (∀ q ∈ asked, ∀ r : Finset α, w q r = uniformWeight q r) →
    IsBest S (aggregate w S) p

def DeterminesStages (asked : Finset (Finset α)) (S : Finset α) : List (Move α) → Prop
  | [] => ∃ p : Finset α, DeterminesDecision asked S p
  | x :: xs => (∃ p : Finset α, DeterminesDecision asked S p) ∧
      DeterminesStages asked (after S x) xs

end SuperquartetCache
-- END SHARED DEFINITIONS
