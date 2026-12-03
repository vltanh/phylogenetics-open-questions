import Mathlib

open scoped BigOperators

namespace Crossover

abbrev Column (n : ℕ) (α : Type) := Fin n → Option α
abbrev Blocks (k n : ℕ) (α : Type) := Fin k → Bool → List (Column n α)

def rowWord {n : ℕ} {α : Type} (columns : List (Column n α)) (i : Fin n) : List α :=
  columns.filterMap (fun c => c i)

def validBlocks {k n : ℕ} {α : Type} (blocks : Blocks k n α) : Prop :=
  (∀ t i, rowWord (blocks t false) i = rowWord (blocks t true) i) ∧
    (∀ t b c, c ∈ blocks t b → ∃ i, (c i).isSome = true)

def child {k n : ℕ} {α : Type} (blocks : Blocks k n α) (choice : Fin k → Bool) :
    List (Column n α) :=
  (List.ofFn fun t => blocks t (choice t)).flatten

inductive PairEvent (α : Type) where
  | left
  | right
  | both (a b : α)

inductive Kind where
  | left
  | right
  | substitution
  deriving DecidableEq

def kind {α : Type} : PairEvent α → Kind
  | .left => .left
  | .right => .right
  | .both _ _ => .substitution

def projection {n : ℕ} {α : Type} (cols : List (Column n α))
    (i j : Fin n) : List (PairEvent α) :=
  cols.filterMap fun c =>
    match c i, c j with
    | none, none => none
    | some _, none => some .left
    | none, some _ => some .right
    | some a, some b => some (.both a b)

noncomputable section

def affineFrom {α : Type} (sub : α → α → ℝ) (g e : ℝ) :
    Option Kind → List (PairEvent α) → ℝ
  | _, [] => 0
  | previous, col :: rest =>
      (match col with
        | .both a b => sub a b
        | .left => if previous = some .left then -e else -g
        | .right => if previous = some .right then -e else -g) +
      affineFrom sub g e (some (kind col)) rest

def affine {α : Type} (sub : α → α → ℝ) (g e : ℝ)
    (events : List (PairEvent α)) : ℝ :=
  affineFrom sub g e none events

def joinBonus {α : Type} (g e : ℝ) (u v : List (PairEvent α)) : ℝ :=
  match u.getLast?.map kind, v.head?.map kind with
  | some .left, some .left => g - e
  | some .right, some .right => g - e
  | _, _ => 0

def decomposedScore {α : Type} (sub : α → α → ℝ) (g e : ℝ)
    (blocks : List (List (PairEvent α))) : ℝ :=
  let visible := blocks.filter (fun block => !block.isEmpty)
  (blocks.map (affine sub g e)).sum +
    ((visible.zip (visible.drop 1)).map (fun p => joinBonus g e p.1 p.2)).sum

def sumOfPairs {n : ℕ} {α : Type} (sub : α → α → ℝ) (g e : ℝ)
    (cols : List (Column n α)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then affine sub g e (projection cols i j) else 0

abbrev Model (k : ℕ) :=
  (Fin k → Bool → ℝ) × (Fin k → Fin k → Bool → Bool → ℝ)

def charged {k : ℕ} (model : Model k) (bits : Fin k → Bool) (t : ℕ) : ℝ :=
  (∑ i : Fin k, if i.val < t then model.1 i (bits i) else 0) +
    ∑ i : Fin k, ∑ j : Fin k,
      if i < j ∧ j.val < t then model.2 i j (bits i) (bits j) else 0

def frontier {k : ℕ} (edge : Fin k → Fin k → Prop) (t : ℕ) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i => i.val < t ∧ ∃ j, t ≤ j.val ∧ edge i j)

def visible {k n : ℕ} (advances : Fin k → Fin n → Bool) (t : Fin k) (a b : Fin n) : Prop :=
  advances t a = true ∨ advances t b = true

def genuineFromPairs {k n : ℕ} (advances : Fin k → Fin n → Bool)
    (edge : Fin k → Fin k → Prop) : Prop :=
  ∀ i j, edge i j → i < j ∧ ∃ a b, a < b ∧
    visible advances i a b ∧ visible advances j a b ∧
    ∀ t, i < t → t < j → ¬ visible advances t a b

def inactive {k n : ℕ} (advances : Fin k → Fin n → Bool) (t : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun i => advances t i = false)

abbrev Matrix := Bool → Bool → ℝ

def compose (u v : Matrix) : Matrix :=
  fun x z => max (u x false + v false z) (u x true + v true z)

def matrixFor {k : ℕ} (model : Model k) (i : Fin k) : Matrix :=
  fun x y => model.1 i y + if h : 0 < i.val then
    model.2 ⟨i.val-1, Nat.lt_trans (Nat.sub_lt h Nat.zero_lt_one) i.isLt⟩ i x y else 0

def productOf {k : ℕ} (model : Model k) : Option Matrix :=
  (List.ofFn (matrixFor model)).foldl (fun acc next =>
    some (match acc with | none => next | some previous => compose previous next)) none

end

end Crossover
