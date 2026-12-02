module

public import Mathlib

/-! Leaf labels follow the tree planarity order and every vertex carries a word
of the prescribed length. Run reduction and low-cost profile alignment preserve
exact threshold feasibility. -/
@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace TandemCost

variable {α : Type*}

/-- Left and right children prescribe the left-to-right order of leaves. -/
inductive History (α : Type*) where
  | leaf (word : List α)
  | fork (word : List α) (left right : History α)

def History.rootWord : History α → List α
  | .leaf w => w
  | .fork w _ _ => w

def History.leafWords : History α → List (List α)
  | .leaf w => [w]
  | .fork _ l r => l.leafWords ++ r.leafWords

abbrev Address := List Bool

def History.vertexLabels : History α → List (Address × List α)
  | .leaf w => [([], w)]
  | .fork w l r =>
    [([], w)] ++ l.vertexLabels.map (fun (p, s) => (false :: p, s)) ++
      r.vertexLabels.map (fun (p, s) => (true :: p, s))

def History.edges : History α → List (Address × Address)
  | .leaf _ => []
  | .fork _ l r =>
    [([], [false]), ([], [true])] ++
      l.edges.map (fun (p, q) => (false :: p, false :: q)) ++
      r.edges.map (fun (p, q) => (true :: p, true :: q))

def historyCost (δ : List α → List α → ℕ) : History α → ℕ
  | .leaf _ => 0
  | .fork w l r => δ w l.rootWord + δ w r.rootWord + historyCost δ l + historyCost δ r

def Fits (S : List (List α)) (m : ℕ) (T : History α) : Prop :=
  T.leafWords = S ∧ ∀ p w, (p, w) ∈ T.vertexLabels → w.length = m

def Feasible (δ : List α → List α → ℕ) (S : List (List α)) (m K : ℕ) : Prop :=
  ∃ T : History α, Fits S m T ∧ historyCost δ T ≤ K

/-- One representative word from each run of equal adjacent words. -/
def runReduction [DecidableEq α] : List (List α) → List (List α)
  | [] => []
  | w :: ws =>
    match runReduction ws with
    | [] => [w]
    | v :: vs => if w = v then v :: vs else w :: v :: vs

def hamming [DecidableEq α] (u v : List α) : ℕ :=
  ((u.zip v).map fun (a, b) => if a = b then 0 else 1).sum

abbrev PairColumn (α : Type*) := Option α × Option α

def pairSpells (A : List (PairColumn α)) (x y : List α) : Prop :=
  A.filterMap Prod.fst = x ∧ A.filterMap Prod.snd = y

def pairCost [DecidableEq α] (A : List (PairColumn α)) : ℕ :=
  (A.map fun (a, b) => if a = b then 0 else 1).sum

/-- Unit-cost alignment distance. Double gaps, if present, have cost zero. -/
noncomputable def editDistance [DecidableEq α] (u v : List α) : ℕ :=
  sInf {c : ℕ | ∃ A : List (PairColumn α), pairSpells A u v ∧ pairCost A = c}

abbrev Column (α : Type*) := Address → Option α

def spells (A : List (Column α)) (p : Address) : List α :=
  A.filterMap fun col => col p

def columnCost [DecidableEq α] (T : History α) (col : Column α) : ℕ :=
  (T.edges.map fun (p, q) => if col p = col q then 0 else 1).sum

def profileCost [DecidableEq α] (T : History α) (A : List (Column α)) : ℕ :=
  (A.map (columnCost T)).sum

def Profile (T : History α) (A : List (Column α)) : Prop :=
  (∀ p w, (p, w) ∈ T.vertexLabels → spells A p = w) ∧
    ∀ col ∈ A, ∃ p w, (p, w) ∈ T.vertexLabels ∧ col p ≠ none

/-- All prefixes consume nearly equal numbers of letters at any two vertices. -/
def InBand (T : History α) (A : List (Column α)) (K : ℕ) : Prop :=
  ∀ i ≤ A.length, ∀ p w, (p, w) ∈ T.vertexLabels →
    ∀ q z, (q, z) ∈ T.vertexLabels →
      (spells (A.take i) p).length ≤ (spells (A.take i) q).length + K

end TandemCost
-- END SHARED DEFINITIONS

namespace TandemCostChallenge

open TandemCost

variable {α : Type*} [DecidableEq α]

/-- Lemma 1, first assertion. Run reduction preserves any cost bound. -/
theorem run_preserves_budget (δ : List α → List α → ℕ)
    (S : List (List α)) (m K : ℕ)
    (hzero : ∀ u : List α, u.length = m → δ u u = 0)
    (htri : ∀ u v w : List α, u.length = m → v.length = m → w.length = m →
      δ u w ≤ δ u v + δ v w) :
    Feasible δ S m K ↔ Feasible δ (runReduction S) m K := by
  sorry

/-- Lemma 1, second assertion. A low-score history has few surviving runs. -/
theorem run_count_bound (δ : List α → List α → ℕ)
    (S : List (List α)) (m K : ℕ)
    (hsymm : ∀ u v : List α, u.length = m → v.length = m → δ u v = δ v u)
    (htri : ∀ u v w : List α, u.length = m → v.length = m → w.length = m →
      δ u w ≤ δ u v + δ v w)
    (hsep : ∀ u v : List α, u.length = m → v.length = m → u ≠ v → 1 ≤ δ u v)
    (h : Feasible δ S m K) :
    (runReduction S).length ≤ 2 * K + 1 := by
  sorry

/-- Lemma 2. A score bound is attained by an edge-compatible profile exactly when it holds
for the minimum sum of unit-cost pair alignments on the fixed labeled tree. -/
theorem glue_alignments (T : History α) (K : ℕ) :
    historyCost editDistance T ≤ K ↔
      ∃ A : List (Column α), Profile T A ∧ profileCost T A ≤ K := by
  sorry

/-- Lemma 3. All profiles below the budget have a bounded prefix difference. -/
theorem profile_in_band (T : History α) (A : List (Column α)) (K : ℕ)
    (h : profileCost T A ≤ K) :
    InBand T A K := by
  sorry

/-- Theorem 4, edit form. The reduced banded search is exact at the original budget. -/
theorem banded_search_exact (S : List (List α)) (m K : ℕ) :
    Feasible editDistance S m K ↔
      (runReduction S).length ≤ 2 * K + 1 ∧
      ∃ (T : History α) (A : List (Column α)),
        Fits (runReduction S) m T ∧ Profile T A ∧ profileCost T A ≤ K ∧ InBand T A K := by
  sorry

/-- Theorem 4, Hamming form. The compressed shapes and coordinatewise costs suffice. -/
theorem hamming_search_exact (S : List (List α)) (m K : ℕ) :
    Feasible hamming S m K ↔
      (runReduction S).length ≤ 2 * K + 1 ∧ Feasible hamming (runReduction S) m K := by
  sorry

end TandemCostChallenge
