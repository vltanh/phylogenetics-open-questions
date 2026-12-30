module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Push

@[expose] public section
namespace MedianBarrier

open Finset
open scoped BigOperators

abbrev Column (α : Type*) := Option α × Option α

def leftWord {α : Type*} (a : List (Column α)) : List α := a.filterMap Prod.fst

def rightWord {α : Type*} (a : List (Column α)) : List α := a.filterMap Prod.snd

def columnCost {α : Type*} (d : α → α → ℕ) (g : ℕ) : Column α → ℕ
  | (none, none) => 0
  | (some _, none) => g
  | (none, some _) => g
  | (some x, some y) => d x y

def alignmentCost {α : Type*} (d : α → α → ℕ) (g : ℕ)
    (a : List (Column α)) : ℕ := (a.map (columnCost d g)).sum

def deleteColumns {α : Type*} (w : List α) : List (Column α) :=
  w.map (fun x => (some x, none))

def editTo {α : Type*} (d : α → α → ℕ) (g : ℕ) : List α → α → ℕ
  | [], _ => g
  | x :: w, y => min (d x y + g * w.length) (g + editTo d g w y)

abbrev Block (n p : ℕ) := {S : Finset (Fin n) // S.card = p}

inductive Letter (n p : ℕ) where
  | hub : Letter n p
  | leaf : Fin n → Letter n p
  | decoy : Block n p → Letter n p
  deriving DecidableEq

def distance {n p : ℕ} (M : ℕ) (x y : Letter n p) : ℕ :=
  if x = y then 0 else
    match x, y with
    | .hub, _ => M
    | _, .hub => M
    | .leaf _, .leaf _ => 2 * (M - 1)
    | .decoy _, .decoy _ => 2 * (M - 1)
    | .leaf i, .decoy S => if i ∈ S.val then M - 1 else 2 * M
    | .decoy S, .leaf i => if i ∈ S.val then M - 1 else 2 * M

def gap (M : ℕ) : ℕ := 3 * M

def symbolDistance {n p : ℕ} (M : ℕ) : Option (Letter n p) → Option (Letter n p) → ℕ
  | none, none => 0
  | some _, none => gap M
  | none, some _ => gap M
  | some x, some y => distance M x y

def IsMetricScoring {α : Type*} (d : α → α → ℕ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
  (∀ x y, x ≠ y → 0 < d x y) ∧ (∀ x y z, d x z ≤ d x y + d y z)

def wordDistance {n p : ℕ} (M : ℕ) (w : List (Letter n p)) (i : Fin n) : ℕ :=
  editTo (distance M) (gap M) w (.leaf i)

def subsetCost {n p : ℕ} (M : ℕ) (A : Finset (Fin n))
    (w : List (Letter n p)) : ℕ := ∑ i ∈ A, wordDistance M w i

def IsMedian {n p : ℕ} (M : ℕ) (A : Finset (Fin n))
    (w : List (Letter n p)) : Prop := ∀ z : List (Letter n p), subsetCost M A w ≤ subsetCost M A z

def IsCandidate {n p : ℕ} (M : ℕ) (w : List (Letter n p)) : Prop :=
  ∃ A : Finset (Fin n), A.Nonempty ∧ A.card ≤ p ∧ IsMedian M A w

def starCost {n p : ℕ} (M : ℕ) (w : List (Letter n p)) : ℕ :=
  subsetCost M Finset.univ w

def leafCost (n M : ℕ) : ℕ := 2 * (M - 1) * (n - 1)

def decoyCost (n p M : ℕ) : ℕ := (M - 1) * p + 2 * M * (n - p)

def poolCost (n p M : ℕ) : ℕ := min (leafCost n M) (decoyCost n p M)

def witnessSize (p q : ℕ) : ℕ := (p + 4) * (q + 1)

def metricStarCost {α : Type*} {n : ℕ} (d : α → α → ℕ)
    (leaves : Fin n → α) (x : α) : ℕ := ∑ i, d x (leaves i)

end MedianBarrier
