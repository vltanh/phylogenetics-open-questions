module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Field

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

noncomputable section

def failure (expected actual : Bool) : ℝ := if actual = expected then 0 else 1

def errorRate {n m : ℕ} {S : Type*} [Fintype S] (w : S → ℝ)
    (trees : S → QueryTree (Cell n m)) (M : Matrix n m) (expected : Bool) : ℝ :=
  ∑ s, w s * failure expected ((trees s).run (flatten M))

def expectedCost {n m : ℕ} {S : Type*} [Fintype S] (w : S → ℝ)
    (trees : S → QueryTree (Cell n m)) (M : Matrix n m) : ℝ :=
  ∑ s, w s * ((trees s).cost (flatten M) : ℝ)

def queryMass {n m : ℕ} {S : Type*} [Fintype S] (w : S → ℝ)
    (trees : S → QueryTree (Cell n m)) (M : Matrix n m) (q : Cell n m) : ℝ :=
  ∑ s, w s * if q ∈ (trees s).visited (flatten M) then (1 : ℝ) else 0

def RandomCorrect {n m : ℕ} {S : Type*} [Fintype S]
    (P : Matrix n m → Prop) (w : S → ℝ) (trees : S → QueryTree (Cell n m)) (ε : ℝ) : Prop :=
  ∀ M, Distinct M →
    (P M → errorRate w trees M true ≤ ε) ∧
    (¬P M → errorRate w trees M false ≤ ε)

end

end DistinctRows

namespace DistinctRowsChallenge

open DistinctRows

theorem rooted_query_lower_bound {n m : ℕ} (hn : 4 ≤ n) (hm : n - 1 ≤ m)
    (t : QueryTree (Cell n m)) (ht : Correct RootedCompatible t) :
    (n - 2) * m - 1 ≤ t.cost (flatten (staircase n m)) := by
  sorry

theorem unrooted_query_lower_bound {n m : ℕ} (hn : 4 ≤ n) (hm : n - 1 ≤ m)
    (t : QueryTree (Cell n m)) (ht : Correct UnrootedCompatible t) :
    (n - 2) * m - 2 ≤ t.cost (flatten (staircase n m)) := by
  sorry

theorem rooted_randomized_lower_bound {n m : ℕ} {S : Type*} [Fintype S]
    (hn : 4 ≤ n) (hm : n - 1 ≤ m) (w : S → ℝ)
    (trees : S → QueryTree (Cell n m)) (hw : ∀ s, 0 ≤ w s) (hs : ∑ s, w s = 1)
    (ε : ℝ) (hcorrect : RandomCorrect RootedCompatible w trees ε) :
    (((n - 2) * m - 1 : ℕ) : ℝ) * (1 - 2 * ε) ≤
      expectedCost w trees (staircase n m) := by
  sorry

theorem unrooted_randomized_lower_bound {n m : ℕ} {S : Type*} [Fintype S]
    (hn : 4 ≤ n) (hm : n - 1 ≤ m) (w : S → ℝ)
    (trees : S → QueryTree (Cell n m)) (hw : ∀ s, 0 ≤ w s) (hs : ∑ s, w s = 1)
    (ε : ℝ) (hcorrect : RandomCorrect UnrootedCompatible w trees ε) :
    (((n - 2) * m - 2 : ℕ) : ℝ) * (1 - 2 * ε) ≤
      expectedCost w trees (staircase n m) := by
  sorry

end DistinctRowsChallenge
