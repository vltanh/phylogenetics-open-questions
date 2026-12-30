module

public import AugistLikelihood.CountDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace AugistLikelihood

abbrev Parent (N : Type*) := Finset N → Option N

variable {N : Type*} [DecidableEq N]

/-- Siblings are replaced by their parent. A missing or occupied parent kills the path. -/
def merge (parent : Parent N) (a p : Finset N) : Option (Finset N) :=
  match parent p with
  | some r => if r ∈ a then none else some (insert r (a \ p))
  | none => none

def outcome (f : Finset N → ℝ) : Option (Finset N) → ℝ
  | some a => f a
  | none => 0

/-- Expected payoff after a prescribed number of uniformly chosen unordered pairs. -/
def pathValue (parent : Parent N) : ℕ → Finset N → (Finset N → ℝ) → ℝ
  | 0, a, f => f a
  | n+1, a, f => (∑ p ∈ a.powersetCard 2,
      outcome (fun b => pathValue parent n b f) (merge parent a p)) / pairs a.card

def atom {α : Type*} [DecidableEq α] (a b : α) : ℝ := if a = b then 1 else 0

def history (parent : Parent N) (n : ℕ) (a b : Finset N) : ℝ :=
  pathValue parent n a (fun c => atom c b)

def waitValue (parent : Parent N) (x : ℝ) (a : Finset N) (f : Finset N → ℝ) : ℝ :=
  ∑ j ∈ range (a.card+1), countMass x a.card j * pathValue parent (a.card-j) a f

def branchMass (parent : Parent N) (x : ℝ) (a b : Finset N) : ℝ :=
  countMass x a.card b.card * history parent (a.card-b.card) a b

inductive Population (N : Type*)
  | tip (a : Finset N)
  | split (left right : Population N) (x y : ℝ)

def validRetention (ok : ℝ → Prop) : Population N → Prop
  | .tip _ => True
  | .split l r x y => validRetention ok l ∧ validRetention ok r ∧ ok x ∧ ok y

/-- Independent draws in the left and right populations, with independent stem histories. -/
def enterValue (parent : Parent N) : Population N → (Finset N → ℝ) → ℝ
  | .tip a, f => f a
  | .split l r x y, f =>
    enterValue parent l fun a =>
      waitValue parent x a fun b =>
        enterValue parent r fun c =>
          waitValue parent y c fun d => f (b ∪ d)

def geneProbability (parent : Parent N) (root : N) (tree : Population N) : ℝ :=
  enterValue parent tree fun a => waitValue parent 0 a fun b => atom b {root}

variable [Fintype N]

def propagate (parent : Parent N) (x : ℝ) (t : Finset N → ℝ) (b : Finset N) : ℝ :=
  ∑ a, t a * branchMass parent x a b

def table (parent : Parent N) : Population N → Finset N → ℝ
  | .tip a => atom a
  | .split l r x y => fun e =>
    ∑ b, ∑ d, propagate parent x (table parent l) b *
      propagate parent y (table parent r) d * atom (b ∪ d) e

end AugistLikelihood
