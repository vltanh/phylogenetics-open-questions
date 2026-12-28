module

public import Mathlib

/-! Ordered trees with equal-length words at all vertices, and their column alignments. -/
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
