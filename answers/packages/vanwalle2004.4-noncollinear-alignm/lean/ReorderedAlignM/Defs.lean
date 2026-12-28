import Mathlib

set_option autoImplicit false

namespace ReorderedAlignM

open scoped BigOperators

inductive Op where
  | m
  | x
  | y
deriving DecidableEq

abbrev StartRule := ℕ → ℕ → Prop
abbrev Weight := ℕ → ℕ → ℚ
abbrev Grid := ℕ → ℕ → Op → WithBot ℚ

noncomputable def waypoint (base ceiling : ℚ) (count : ℕ) (s : Option ℚ) : ℚ :=
  match s with
  | none => base
  | some c => if 0 < c then min ceiling (count * c) else base

inductive AffinePath (w : Weight) (opening extension : ℚ) (first : StartRule) :
    ℕ → ℕ → Op → ℚ → Prop
  | start (i j : ℕ) (h : first i j) : AffinePath w opening extension first i j .m (w i j)
  | matchStep {i j : ℕ} {op : Op} {v : ℚ}
      (h : AffinePath w opening extension first i j op v) :
      AffinePath w opening extension first (i + 1) (j + 1) .m (v + w (i + 1) (j + 1))
  | xOpen {i j : ℕ} {v : ℚ} (h : AffinePath w opening extension first i j .m v) :
      AffinePath w opening extension first (i + 1) j .x (v - opening)
  | xExtend {i j : ℕ} {v : ℚ} (h : AffinePath w opening extension first i j .x v) :
      AffinePath w opening extension first (i + 1) j .x (v - extension)
  | yOpen {i j : ℕ} {v : ℚ} (h : AffinePath w opening extension first i j .m v) :
      AffinePath w opening extension first i (j + 1) .y (v - opening)
  | yExtend {i j : ℕ} {v : ℚ} (h : AffinePath w opening extension first i j .y v) :
      AffinePath w opening extension first i (j + 1) .y (v - extension)

def shift (a : ℚ) : WithBot ℚ → WithBot ℚ :=
  Option.map (fun score => score + a)

noncomputable def Recurrence (w : Weight) (opening extension : ℚ) (first : StartRule)
    (G : Grid) : Prop := by
  classical
  exact ∀ i j,
    G i j .m = shift (w i j) (max (if first i j then (0 : WithBot ℚ) else ⊥)
      (if 0 < i ∧ 0 < j then
        max (G (i - 1) (j - 1) .m) (max (G (i - 1) (j - 1) .x) (G (i - 1) (j - 1) .y))
       else ⊥)) ∧
    G i j .x = (if 0 < i then
      max (shift (-opening) (G (i - 1) j .m)) (shift (-extension) (G (i - 1) j .x)) else ⊥) ∧
    G i j .y = (if 0 < j then
      max (shift (-opening) (G i (j - 1) .m)) (shift (-extension) (G i (j - 1) .y)) else ⊥)

def Optimum (P : ℚ → Prop) : WithBot ℚ → Prop
  | none => ∀ a, ¬P a
  | some a => P a ∧ ∀ b, P b → b ≤ a

structure Span where
  lo : ℕ
  hi : ℕ

def DisjointSpans (a b : Span) : Prop := a.hi ≤ b.lo ∨ b.hi ≤ a.lo

structure Block where
  x : Span
  y : Span
  score : ℚ

def SameSpans (a b : Block) : Prop := a.x = b.x ∧ a.y = b.y

def Packing {α : Type*} (block : α → Block) (S : Finset α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
    DisjointSpans (block a).x (block b).x ∧ DisjointSpans (block a).y (block b).y

def OneTrack {α : Type*} (span : α → Span) (S : Finset α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → DisjointSpans (span a) (span b)

abbrev DomainPair (X Y : Type*) := X × Y

def Assignment {X Y : Type*} (S : Finset (DomainPair X Y)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a.1 ≠ b.1 ∧ a.2 ≠ b.2

def Value {α : Type*} (w : α → ℚ) (S : Finset α) : ℚ :=
  ∑ a ∈ S, w a

def ExactFamily {α X Y : Type*} (edge : α → DomainPair X Y) (S : Finset α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (edge a).1 ≠ (edge b).1 ∧ (edge a).2 ≠ (edge b).2

def Reach {V : Type*} («matches» : V → V → Prop) : V → V → Prop :=
  Relation.EqvGen «matches»

def ResidueUnique {V R : Type*} (row : V → R) («matches» : V → V → Prop) : Prop :=
  ∀ a b, row a = row b → Reach «matches» a b → a = b

def ComponentOrder {V : Type*} («matches» next : V → V → Prop) (a b : V) : Prop :=
  ∃ i j, Reach «matches» a i ∧ next i j ∧ Reach «matches» j b

def Acyclic {V : Type*} (arc : V → V → Prop) : Prop :=
  ∀ v, ¬Relation.TransGen arc v v

def ColumnRank {V R : Type*} (row : V → R) («matches» next : V → V → Prop)
    (rank : V → ℕ) : Prop :=
  (∀ a b, «matches» a b → rank a = rank b) ∧
  (∀ a b, row a = row b → rank a = rank b → a = b) ∧
  (∀ a b, next a b → rank a < rank b)

end ReorderedAlignM
