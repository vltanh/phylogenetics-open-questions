module

public import Mathlib

public noncomputable section

namespace MaskedQuartets

abbrev Four (n : ℕ) := {q : Finset (Fin n) // q.card = 4}
variable {n : ℕ}
variable {q : Four n}
abbrev Split (q : Four n) :=
  {p : Finset (Finset (Fin n)) // p.card = 2 ∧
    (∀ a ∈ p, a.card = 2) ∧ p.biUnion id = q.val}
abbrev Table (n : ℕ) := (q : Four n) → Option (Split q)

inductive Tree (n : ℕ) where
  | leaf (taxon : Fin n)
  | fork (left right : Tree n)

def taxa : Tree n → List (Fin n)
  | .leaf x => [x]
  | .fork l r => taxa l ++ taxa r

def Complete (t : Tree n) : Prop :=
  (taxa t).Nodup ∧ (taxa t).toFinset = Finset.univ

def SplitCharge (a b : Finset (Fin n)) (p : Split (n := n) q) : Prop :=
  let exterior := Finset.univ \ (a ∪ b)
  (∃ x ∈ p.val, ∃ y ∈ p.val, x ≠ y ∧ x ⊆ a ∧ y ⊆ b) ∨
  (∃ x ∈ p.val, ∃ y ∈ p.val, x ≠ y ∧
    ((x ⊆ a ∧ (y ∩ b).card = 1) ∨ (x ⊆ b ∧ (y ∩ a).card = 1)) ∧
    (y ∩ exterior).card = 1)

def Displays (p : Split (n := n) q) : Tree n → Prop
  | .leaf _ => False
  | .fork l r => SplitCharge (taxa l).toFinset (taxa r).toFinset p ∨
      Displays p l ∨ Displays p r

noncomputable def observed (table : Table n) : Finset (Four n) := by
  classical
  exact Finset.univ.filter fun q => (table q).isSome

noncomputable def agreement (table : Table n) (tree : Tree n) : ℕ := by
  classical
  exact (Finset.univ.filter fun q => ∃ p, table q = some p ∧ Displays p tree).card

noncomputable def bestAgreement (table : Table n) : ℕ :=
  sSup {k | ∃ tree : Tree n, Complete tree ∧ agreement table tree = k}

noncomputable def density (table : Table n) : ℝ :=
  (observed table).card / ((Nat.choose n 4 : ℕ) : ℝ)

noncomputable def score (table : Table n) : ℝ :=
  (bestAgreement table : ℝ) / ((Nat.choose n 4 : ℕ) : ℝ)

noncomputable def distance (table : Table n) : ℝ := density table - score table
noncomputable def relativeDistance (table : Table n) : ℝ := distance table / density table

def Compatible (table : Table n) : Prop :=
  ∃ tree : Tree n, Complete tree ∧ ∀ q p, table q = some p → Displays p tree

inductive Strategy (n : ℕ) where
  | decide (accept : Bool)
  | query (q : Four n) (next : Option (Split q) → Strategy n)

def run (table : Table n) : Strategy n → Bool
  | .decide answer => answer
  | .query q next => run table (next (table q))

def UsesAtMost : ℕ → Strategy n → Prop
  | _, .decide _ => True
  | 0, .query _ _ => False
  | budget + 1, .query _ next => ∀ reply, UsesAtMost budget (next reply)

end MaskedQuartets
