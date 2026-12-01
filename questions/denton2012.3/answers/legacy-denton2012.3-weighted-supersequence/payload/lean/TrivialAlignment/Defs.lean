import Mathlib

noncomputable section
open scoped BigOperators List Classical

namespace TrivialAlignment

abbrev Column (n : ℕ) (α : Type*) := Fin (n + 1) → Option α
abbrev Alignment (n : ℕ) (α : Type*) := List (Column n α)

def wordWeight {α : Type*} (π : α → ℝ) (w : List α) : ℝ :=
  (w.map π).prod

def row {n : ℕ} {α : Type*} (A : Alignment n α) (i : Fin (n + 1)) : List α :=
  A.filterMap (fun c => c i)

def Realizes {n : ℕ} {α : Type*} (A : Alignment n α)
    (input : Fin (n + 1) → List α) : Prop := ∀ i, row A i = input i

def Common {n : ℕ} {α : Type*} (input : Fin (n + 1) → List α) (w : List α) : Prop :=
  ∀ i, input i <+ w

def columnSupport {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (c : Column n α) : Finset α :=
  Finset.univ.filter (fun a => ∃ i, c i = some a)

def columnLetters {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (c : Column n α) : List α := (columnSupport c).toList

def expand {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Alignment n α) : List α := A.flatMap columnLetters

def columnBound {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (π : α → ℝ) (c : Column n α) : ℝ := ∏ a ∈ columnSupport c, π a

/-- The actual probability of a column when every tree edge has length zero:
one root state with law π is shared by all leaves, and missing entries impose
no restriction.  In particular an all-gap column has probability one. -/
def zeroMass {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (π : α → ℝ) (c : Column n α) : ℝ :=
  ∑ a, if (∀ i, c i = none ∨ c i = some a) then π a else 0

def zeroLikelihood {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (π : α → ℝ) (A : Alignment n α) : ℝ := (A.map (zeroMass π)).prod

end TrivialAlignment
