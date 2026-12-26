module

public import Mathlib

/-! Concrete finite objects for a decorated, triangle-free, single gall.
The hybrid port is distinguished.  Its remaining ports form a linear word,
up to reversal.  Pendant trees are common to all networks in a profile.
-/
@[expose] public section

namespace GallConsensus
open Finset

def loss {α : Type*} [DecidableEq α] (a b : α) : ℕ := if a = b then 0 else 1

def between (a x b : ℕ) : Prop := (a < x ∧ x < b) ∨ (b < x ∧ x < a)

instance betweenDecidable (a x b : ℕ) : Decidable (between a x b) := by
  unfold between
  infer_instance

/-- Codes 0,1,2 mean that the anchor O, the first variable, or the second
variable is opposite H in the four-cycle H,O,a,b, respectively. -/
def anchorCode (o a b : ℕ) : Fin 3 :=
  if between a o b then 0 else if between o a b then 1 else 2

/-- Unfold at O by following the right side with the reversed left side.
Positions lie in [0,m]. O occupies o and variables avoid o. -/
def repairRank (m o a : ℕ) : ℕ :=
  if o < a then a - o - 1 else m - 1 - a

/-- A candidate rank function for O plus m ordinary attachments. -/
structure Gall (m : ℕ) where
  rank : Fin (m + 1) → Fin (m + 1)
  injective : Function.Injective rank

def Gall.anchor {m : ℕ} (g : Gall m) : ℕ := (g.rank 0).val
def Gall.variable {m : ℕ} (g : Gall m) (x : Fin m) : ℕ := (g.rank x.succ).val

/-- A rank function for a Kemeny input/candidate ranking. -/
structure Ranking (m : ℕ) where
  rank : Fin m → Fin m
  injective : Function.Injective rank

def pairCode {m : ℕ} (r : Ranking m) (a b : Fin m) : Fin 3 :=
  if r.rank a < r.rank b then 1 else 2

def pairs (m : ℕ) : Finset (Fin m × Fin m) := univ.filter (fun p => p.1 < p.2)
def subsets (m k : ℕ) : Finset (Finset (Fin m)) := univ.powersetCard k

/-- The middle of three distinct ranked ports, retained as a singleton set. -/
def middleSet {α : Type*} [DecidableEq α] (r : α → ℕ) (q : Finset α) : Finset α :=
  q.filter (fun x => (q.filter (fun y => r y < r x)).card = 1)

/-- The unordered 2|2 split of four ranked ports. -/
def splitSet {α : Type*} [DecidableEq α] (r : α → ℕ) (q : Finset α) :
    Finset (Finset α) :=
  let early := q.filter (fun x => (q.filter (fun y => r y < r x)).card < 2)
  {early, q \ early}

def variableSet {m : ℕ} (q : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  q.map ⟨Fin.succ, Fin.succ_injective m⟩

def inputRank {m : ℕ} (r : Ranking m) (x : Fin (m + 1)) : ℕ :=
  Fin.cases 0 (fun y => (r.rank y).val + 1) x

def anchorLoss {m : ℕ} (g : Gall m) (r : Ranking m) : ℕ :=
  ∑ p ∈ pairs m, loss (anchorCode g.anchor (g.variable p.1) (g.variable p.2))
    (pairCode r p.1 p.2)

def kendallLoss {m : ℕ} (r s : Ranking m) : ℕ :=
  ∑ p ∈ pairs m, loss (pairCode r p.1 p.2) (pairCode s p.1 p.2)

def hybridResidual {m : ℕ} (g : Gall m) (r : Ranking m) : ℕ :=
  ∑ q ∈ subsets m 3,
    loss (middleSet g.variable q) (middleSet (fun x => (r.rank x).val) q)

def anchorResidual {m : ℕ} (g : Gall m) (r : Ranking m) : ℕ :=
  ∑ q ∈ subsets m 3,
    loss (splitSet (fun x => (g.rank x).val) (insert 0 (variableSet q)))
      (splitSet (inputRank r) (insert 0 (variableSet q)))

def ordinaryResidual {m : ℕ} (g : Gall m) (r : Ranking m) : ℕ :=
  ∑ q ∈ subsets m 4,
    loss (splitSet g.variable q) (splitSet (fun x => (r.rank x).val) q)

/-- Sum over the four varying, disjoint types of taxon quartet.  There are
K^2 copies of H,O,a,b, K of H,a,b,c, K of O,a,b,c, and one of a,b,c,d.
Quartets repeating a pendant attachment have the common fixed restriction. -/
def fullDistance {m : ℕ} (K : ℕ) (g : Gall m) (r : Ranking m) : ℕ :=
  K * K * anchorLoss g r +
    K * hybridResidual g r + K * anchorResidual g r + ordinaryResidual g r

def fullScore {m : ℕ} (K : ℕ) (g : Gall m) (profile : List (Ranking m)) : ℕ :=
  (profile.map (fullDistance K g)).sum

def anchorScore {m : ℕ} (g : Gall m) (profile : List (Ranking m)) : ℕ :=
  (profile.map (anchorLoss g)).sum

def kendallScore {m : ℕ} (r : Ranking m) (profile : List (Ranking m)) : ℕ :=
  (profile.map (kendallLoss r)).sum

def remainder {m : ℕ} (K : ℕ) (g : Gall m) (profile : List (Ranking m)) : ℕ :=
  (profile.map (fun r => K * hybridResidual g r + K * anchorResidual g r +
    ordinaryResidual g r)).sum

def residualCap (m M K : ℕ) : ℕ := M * (2 * K * m.choose 3 + m.choose 4)
def cloneSize (m M : ℕ) : ℕ := 2 * M * m.choose 3 + M * m.choose 4 + 1

/-- A legal schedule inserts each remaining port exactly once. -/
inductive Completion {α : Type*} [DecidableEq α] : Finset α → List α → Prop
  | nil : Completion ∅ []
  | cons {R : Finset α} {x : α} {xs : List α} :
      x ∈ R → Completion (R.erase x) xs → Completion R (x :: xs)

def routeCost {α : Type*} [DecidableEq α] (step : Finset α → α → ℕ) :
    Finset α → List α → ℕ
  | _, [] => 0
  | S, x :: xs => step S x + routeCost step (insert x S) xs

/-- Bellman recurrence. In its intended call fuel=R.card. Each subproblem
is indexed only by its already placed subset S (R is its complement). -/
noncomputable def best {α : Type*} [DecidableEq α]
    (step : Finset α → α → ℕ) : ℕ → Finset α → Finset α → ℕ
  | 0, _, _ => 0
  | k + 1, S, R => if h : R.Nonempty then
      R.inf' h (fun x => step S x + best step k (insert x S) (R.erase x)) else 0

end GallConsensus
