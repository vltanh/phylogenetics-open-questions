module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace DistinctRows

abbrev Matrix (n m : ℕ) := Fin n → Fin m → Bool
abbrev Cell (n m : ℕ) := Fin n × Fin m

def Distinct {n m : ℕ} (M : Matrix n m) : Prop := Function.Injective M

/-- The directed-character perfect-phylogeny criterion (Gusfield, Lemma 1). -/
def RootedCompatible {n m : ℕ} (M : Matrix n m) : Prop :=
  ∀ j k : Fin m,
    (∀ i, M i j = true → M i k = true) ∨
    (∀ i, M i k = true → M i j = true) ∨
    (∀ i, ¬(M i j = true ∧ M i k = true))

/-- The undirected-character four-gamete criterion. -/
def UnrootedCompatible {n m : ℕ} (M : Matrix n m) : Prop :=
  ∀ j k : Fin m, ¬ ∃ a b c d : Fin n,
    M a j = true ∧ M a k = true ∧
    M b j = true ∧ M b k = false ∧
    M c j = false ∧ M c k = true ∧
    M d j = false ∧ M d k = false

def flip {n m : ℕ} (M : Matrix n m) (q : Cell n m) : Matrix n m :=
  fun i j => if (i,j) = q then !(M i j) else M i j

def threshold (n : ℕ) (j : ℕ) : ℕ := min j (n - 2)

def staircase (n m : ℕ) : Matrix n m :=
  fun i j => decide (i.val ≤ threshold n j.val)

/-- Each column has n-2 candidate sensitive rows; column 1 has one exception. -/
def candidateRow {n m : ℕ} (a : Fin (n - 2)) (j : Fin m) : Fin n :=
  ⟨if a.val < threshold n j.val then a.val else a.val + 2, by
    split_ifs <;> omega⟩

def candidateCell {n m : ℕ} (p : Fin (n - 2) × Fin m) : Cell n m :=
  (candidateRow p.1 p.2, p.2)

def rootedParameters (n m : ℕ) : Finset (Fin (n - 2) × Fin m) :=
  Finset.univ.filter fun p => ¬(p.1.val = 0 ∧ p.2.val = 1)

def unrootedParameters (n m : ℕ) : Finset (Fin (n - 2) × Fin m) :=
  (rootedParameters n m).filter fun p => ¬(p.1.val = n-3 ∧ p.2.val = n-3)

def rootedCells (n m : ℕ) : Finset (Cell n m) :=
  (rootedParameters n m).image candidateCell

def unrootedCells (n m : ℕ) : Finset (Cell n m) :=
  (unrootedParameters n m).image candidateCell

inductive QueryTree (Q : Type*) where
  | answer : Bool → QueryTree Q
  | query : Q → QueryTree Q → QueryTree Q → QueryTree Q

namespace QueryTree

def run {Q : Type*} : QueryTree Q → (Q → Bool) → Bool
  | .answer b, _ => b
  | .query q t₀ t₁, x => if x q then t₁.run x else t₀.run x

def visited {Q : Type*} [DecidableEq Q] : QueryTree Q → (Q → Bool) → Finset Q
  | .answer _, _ => ∅
  | .query q t₀ t₁, x => insert q (if x q then t₁.visited x else t₀.visited x)

def cost {Q : Type*} : QueryTree Q → (Q → Bool) → ℕ
  | .answer _, _ => 0
  | .query q t₀ t₁, x => 1 + if x q then t₁.cost x else t₀.cost x

end QueryTree

def flatten {n m : ℕ} (M : Matrix n m) : Cell n m → Bool := fun q => M q.1 q.2

def Correct {n m : ℕ} (P : Matrix n m → Prop) (t : QueryTree (Cell n m)) : Prop :=
  ∀ M, Distinct M → (t.run (flatten M) = true ↔ P M)

end DistinctRows
