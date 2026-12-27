import Mathlib

/- Independent statement definitions; intentional target holes only. -/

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

namespace SuperquartetCacheChallenge

open SuperquartetCache
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

theorem incremental_exact (w : Weight α) (S : Finset α) (x : Move α) :
    update w S x (aggregate w S) = aggregate w (after S x) := by
  sorry

theorem confidence_exact (w : Weight α) (S : Finset α) (x : Move α) (p : Finset α) :
    confidence (after S x) (update w S x (aggregate w S)) p =
      confidence (after S x) (aggregate w (after S x)) p := by
  sorry

theorem greedy_trace_exact (w : Weight α) (pick : Chooser α) (fuel : ℕ) (S : Finset α) :
    incrementalChoices w pick fuel S (aggregate w S) = fullChoices w pick fuel S := by
  sorry

theorem born_membership (S : Finset α) (x : Move α) (hf : x.fresh ∉ survivors S x)
    (q : Finset α) :
    q ∈ born S x ↔ q ⊆ after S x ∧ q.card = 4 ∧ x.fresh ∈ q := by
  sorry

theorem born_card (S : Finset α) (x : Move α) (hf : x.fresh ∉ survivors S x) :
    (born S x).card = (survivors S x).card.choose 3 := by
  sorry

theorem born_not_previously_seen (S U : Finset α) (x : Move α)
    (hf : x.fresh ∉ U) (hSU : S ⊆ U) (q : Finset α) (hq : q ∈ born S x) :
    ¬q ⊆ U := by
  sorry

theorem actual_full_cost (U S : Finset α) (xs : List (Move α))
    (h : LegalRun U S xs) (hc : S.card = xs.length + 4) :
    actualFullCost S xs = fullCalls xs.length := by
  sorry

theorem actual_cache_cost (U S : Finset α) (xs : List (Move α))
    (h : LegalRun U S xs) (hc : S.card = xs.length + 4) :
    actualCacheCost S xs = birthCalls xs.length := by
  sorry

theorem actual_death_cost (U S : Finset α) (xs : List (Move α))
    (h : LegalRun U S xs) (hc : S.card = xs.length + 4) :
    actualDeathCost S xs = deathCalls xs.length := by
  sorry

theorem actual_recompute_cost (U S : Finset α) (xs : List (Move α))
    (h : LegalRun U S xs) (hc : S.card = xs.length + 4) :
    actualCacheCost S xs + actualDeathCost S xs = 2 * birthCalls xs.length - 1 := by
  sorry

theorem required_keys_card (U S : Finset α) (xs : List (Move α))
    (h : LegalRun U S xs) (hc : S.card = xs.length + 4) :
    (requiredKeys S xs).card = birthCalls xs.length := by
  sorry

theorem full_calls_closed (t : ℕ) : fullCalls t = (t + 5).choose 5 := by
  sorry

theorem birth_calls_closed (t : ℕ) :
    birthCalls t = (t + 4).choose 4 + (t + 3).choose 4 := by
  sorry

theorem death_calls_closed (t : ℕ) : deathCalls t + 1 = birthCalls t := by
  sorry

theorem recompute_calls_closed (t : ℕ) :
    recomputeCalls t = 2 * birthCalls t - 1 := by
  sorry

theorem uniform_normalized (q : Finset α) (hq : q.card = 4) :
    PositiveNormalized q (uniformWeight q) := by
  sorry

theorem signal_normalized (q r : Finset α) (hq : q.card = 4)
    (hrq : r ⊆ q) (hrc : r.card = 2) :
    PositiveNormalized q (signal q r) := by
  sorry

theorem disfavored_split (q p : Finset α) (hq : q.card = 4) (hp : p.card = 2) :
    ∃ r : Finset α, r ⊆ q ∧ r.card = 2 ∧ p ≠ r ∧ p ≠ q \ r := by
  sorry

theorem missing_quartet_changes_decision (S q p : Finset α)
    (asked : Finset (Finset α)) (hq : q ∈ quartets S) (hmiss : q ∉ asked)
    (hp : p ∈ S.powersetCard 2) :
    ∃ r : Finset α, r ⊆ q ∧ r.card = 2 ∧
      (∀ z : Finset α, z.card = 4 → PositiveNormalized z (changeOne q r z)) ∧
      (∀ z ∈ asked, ∀ s : Finset α, changeOne q r z s = uniformWeight z s) ∧
      aggregate (changeOne q r) S p < aggregate (changeOne q r) S r := by
  sorry

theorem transcript_lower_bound (U S : Finset α) (xs : List (Move α))
    (asked : Finset (Finset α)) (h : LegalRun U S xs)
    (hc : S.card = xs.length + 4) (hd : DeterminesStages asked S xs) :
    birthCalls xs.length ≤ asked.card := by
  sorry

end SuperquartetCacheChallenge
