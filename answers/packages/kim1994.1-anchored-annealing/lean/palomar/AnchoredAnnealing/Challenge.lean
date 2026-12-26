module

public import Mathlib

@[expose] public section

namespace AnchoredAnnealingChallenge

open scoped BigOperators
noncomputable section

inductive Direction where
  | matched
  | left
  | right
deriving DecidableEq

abbrev Column (r : ℕ) (α : Type) := Fin r → Option α
abbrev Alignment (r : ℕ) (α : Type) := List (Column r α)
abbrev Pair (r : ℕ) := Fin r × Fin r

structure Scoring (r : ℕ) (α : Type) where
  base : Pair r → Option α → Option α → ℝ
  opensLeft : Pair r → ℝ
  opensRight : Pair r → ℝ
  leftNonnegative : ∀ p, 0 ≤ opensLeft p
  rightNonnegative : ∀ p, 0 ≤ opensRight p

def pairSet (r : ℕ) : Finset (Pair r) :=
  Finset.univ.filter (fun p : Pair r => p.1 < p.2)

def direction {r : ℕ} {α : Type} (p : Pair r) (c : Column r α) : Option Direction :=
  match c p.1, c p.2 with
  | none, none => none
  | some _, none => some .left
  | none, some _ => some .right
  | some _, some _ => some .matched

def openCost {r : ℕ} {α : Type} (m : Scoring r α) (p : Pair r) : Direction → ℝ
  | .matched => 0
  | .left => m.opensLeft p
  | .right => m.opensRight p

def pairCost {r : ℕ} {α : Type} (m : Scoring r α) (p : Pair r) :
    Direction → Alignment r α → ℝ
  | _, [] => 0
  | prev, col :: rest =>
    match direction p col with
    | none => pairCost m p prev rest
    | some current =>
      m.base p (col p.1) (col p.2) +
        (if current = prev then 0 else openCost m p current) +
        pairCost m p current rest

def scoreFrom {r : ℕ} {α : Type} (m : Scoring r α)
    (incoming : Pair r → Direction) (a : Alignment r α) : ℝ :=
  ∑ p ∈ pairSet r, pairCost m p (incoming p) a

def score {r : ℕ} {α : Type} (m : Scoring r α) (a : Alignment r α) : ℝ :=
  scoreFrom m (fun _ => .matched) a

def active {r : ℕ} {α : Type} (m : Scoring r α) (p : Pair r) : Prop :=
  0 < m.opensLeft p ∨ 0 < m.opensRight p

def coversActive {r : ℕ} {α : Type} (m : Scoring r α) (anchor : Alignment r α) : Prop :=
  ∀ p ∈ pairSet r, active m p → ∃ col ∈ anchor, (direction p col).isSome = true

def anchorHistory {r : ℕ} {α : Type} (m : Scoring r α)
    (anchor : Alignment r α) (p : Pair r) : Direction := by
  classical
  exact if active m p then
    (((anchor.filterMap (direction p)).getLast?).getD .matched)
  else .matched

def compatible {r : ℕ} {α : Type} (words : Fin r → List α)
    (width : ℕ) (a : Alignment r α) : Prop :=
  a.length = width ∧ ∀ i, a.filterMap (fun col => col i) = words i

def separating {r : ℕ} {α : Type} (m : Scoring r α) (anchor : Alignment r α) : Prop :=
  ∀ (leftWords rightWords : Fin r → List α) (leftWidth rightWidth : ℕ),
    ∃ f h : Alignment r α → ℝ,
      ∀ left right, compatible leftWords leftWidth left → compatible rightWords rightWidth right →
        score m (left ++ anchor ++ right) = f left + h right

theorem natural_gap_separator_iff {r : ℕ} {α : Type} [Nonempty α]
    (m : Scoring r α) (anchor : Alignment r α) :
    separating m anchor ↔ coversActive m anchor := by
  sorry

theorem splice_score {r : ℕ} {α : Type} (m : Scoring r α)
    (left anchor right : Alignment r α) (covers : coversActive m anchor) :
    score m (left ++ anchor ++ right) =
      score m (left ++ anchor) + scoreFrom m (anchorHistory m anchor) right := by
  sorry

def alternatingConcat {r : ℕ} {α : Type} (pieces : List (Alignment r α × Alignment r α))
    (last : Alignment r α) : Alignment r α :=
  (pieces.flatMap (fun piece => piece.1 ++ piece.2)) ++ last

def localTotal {r : ℕ} {α : Type} (m : Scoring r α) :
    (Pair r → Direction) → List (Alignment r α × Alignment r α) → Alignment r α → ℝ
  | incoming, [], last => scoreFrom m incoming last
  | incoming, (interval, anchor) :: rest, last =>
    scoreFrom m incoming (interval ++ anchor) +
      localTotal m (anchorHistory m anchor) rest last

theorem interval_score_sum {r : ℕ} {α : Type} (m : Scoring r α)
    (pieces : List (Alignment r α × Alignment r α)) (last : Alignment r α)
    (covers : ∀ piece ∈ pieces, coversActive m piece.2) :
    score m (alternatingConcat pieces last) = localTotal m (fun _ => .matched) pieces last := by
  sorry

def patch {b : ℕ} {State : Type} (update : Fin b → State → State)
    (state : Fin b → State) (i : Fin b) : Fin b → State :=
  fun j => if j = i then update i (state i) else state j

theorem independent_serial_round {b : ℕ} {State : Type}
    (update : Fin b → State → State) (state : Fin b → State) (order : List (Fin b))
    (everyOnce : order.Perm (List.finRange b)) :
    order.foldl (patch update) state = fun i => update i (state i) := by
  sorry

abbrev ExtendedCost := WithTop ℝ

def budgetTable : List (ℕ → ExtendedCost) → ℕ → ExtendedCost
  | [], _ => 0
  | block :: rest, budget =>
    (Finset.range (budget + 1)).inf (fun d => block d + budgetTable rest (budget - d))

def admissibleAllocationCosts (localCosts : List (ℕ → ExtendedCost))
    (budget : ℕ) : Set ExtendedCost :=
  { c | ∃ widths : List ℕ, widths.length = localCosts.length ∧ widths.sum ≤ budget ∧
      c = (List.zipWith (fun f d => f d) localCosts widths).sum }

theorem shared_width_recurrence_exact (localCosts : List (ℕ → ExtendedCost)) (budget : ℕ) :
    IsLeast (admissibleAllocationCosts localCosts budget) (budgetTable localCosts budget) := by
  sorry

end

end AnchoredAnnealingChallenge
