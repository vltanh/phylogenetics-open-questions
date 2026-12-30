module

public import MulticopyScoring.TreeDefs

@[expose] public section

noncomputable section
open Finset

namespace MulticopyScoringDraft

/-- Unfold a nonempty acyclic set of alternatives into a binary expression. -/
inductive Search (A : Type*) where
  | terminal : Search A
  | split : A → Search A → Search A → Search A
  | alt : Search A → Search A → Search A

inductive Decision (A : Type*) where
  | terminal : Decision A
  | split : A → Decision A → Decision A → Decision A

variable {A : Type*}

def choices : Search A → Set (Decision A)
  | .terminal => {Decision.terminal}
  | .split a p q => {t | ∃ x ∈ choices p, ∃ y ∈ choices q, t = .split a x y}
  | .alt p q => choices p ∪ choices q

def score (w : A → ℕ) : Decision A → ℕ
  | .terminal => 0
  | .split a x y => w a + score w x + score w y

def optimum (w : A → ℕ) : Search A → Decision A
  | .terminal => .terminal
  | .split a p q => .split a (optimum w p) (optimum w q)
  | .alt p q =>
      let x := optimum w p
      let y := optimum w q
      if score w y ≤ score w x then x else y

def twice {S : Type*} [DecidableEq S] (forest : List (Family S)) (c : Paint S) : ℕ :=
  packedWeight forest c * 2

end MulticopyScoringDraft
