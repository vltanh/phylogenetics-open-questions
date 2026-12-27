module

public import CoverTransfer.RepairDefs

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

/-- The ordinary incoming arc at a vertex is stored by its head. Binary choices have
their own indices. The rank constraints cover the entire directed graph. -/
structure DAG (V R S : Type) where
  ordinary : V → Option V
  row : V → Option R
  head : R → V
  parent : R → Bool → V
  fixed : V → Option S
  rank : V → ℕ
  index : ∀ v r, row v = some r ↔ head r = v
  separate : ∀ r, ordinary (head r) = none
  rises : ∀ v a, ordinary v = some a → rank a < rank v
  lower : ∀ r b, rank (parent r b) < rank (head r)

variable {V R S : Type}

/-- A path through ordinary arcs, represented by the set of heads of its arcs. -/
inductive Route (parent : V → Option V) (a : V) : V → Finset V → Prop
  | start : Route parent a a ∅
  | extend {x A y} (prev : Route parent a x A)
      (arc : parent y = some x) (fresh : y ∉ A) :
      Route parent a y (insert y A)

structure Tracks (N : DAG V R S) where
  tip : R → V
  edges : R → Finset V
  chain : ∀ r, Route N.ordinary (N.head r) (tip r) (edges r)

abbrev Tag := Bool × Bool

def matchesTips (N : DAG V R S) (x : V → S) :=
  ∀ v c, N.fixed v = some c → x v = c

def fixedIndicators (N : DAG V R S) (p : V → Option S) :=
  ∀ v c, N.fixed v = some c → p v = some c

def flag (u : Option S) (s : S) : ℕ := if u = some s then 1 else 0

def implication (u v : Option S) (s : S) : ℕ := flag u s - flag v s

def backward [Fintype S] (a b : Option S) :=
  ∑ s, implication b a s

def directed [Fintype S] (a b : Option S) (d : S) :=
  ∑ s, if d = s then implication a b s else implication b a s

def baseClause (a b : Option S) (d : S) :=
  (1 - flag a d) * (1 - flag b d)

def support [Fintype S] (z a : Option S) (d : S) :=
  ∑ s, if s = d then 0 else implication z a s

def among (a b s : S) : ℕ :=
  if s = a ∨ s = b then 0 else 1

def edgeDiff (N : DAG V R S) (x : V → S) (v : V) : ℕ :=
  match N.ordinary v with
  | none => 0
  | some u => edit (x u) (x v)

def reticDiff (N : DAG V R S) (x : V → S) (r : R) : ℕ :=
  among (x (N.parent r false)) (x (N.parent r true)) (x (N.head r))

def objective [Fintype V] [Fintype R] (N : DAG V R S) (x : V → S) :=
  (∑ v, edgeDiff N x v) + ∑ r, reticDiff N x r

def switchCost [Fintype V] [Fintype R] (N : DAG V R S) (x : V → S) (b : R → Bool) :=
  (∑ v, edgeDiff N x v) + ∑ r, edit (x (N.parent r (b r))) (x (N.head r))

def anchor {N : DAG V R S} (A : Tracks N) (r : R) := N.fixed (A.tip r)

def reversal {N : DAG V R S} (A : Tracks N) (tag : R → Tag) (r : R) :=
  if (tag r).2 then anchor A r else none

def parentAt (N : DAG V R S) (tag : R → Tag) (v : V) : Option V :=
  match N.ordinary v with
  | some u => some u
  | none => (N.row v).map (fun r => N.parent r (tag r).1)

def completion (N : DAG V R S) (tag : R → Tag) (p : V → Option S) (x : V → S) :=
  (∀ v s, p v = some s → x v = s) ∧
  (∀ v a, p v = none → parentAt N tag v = some a → x v = x a)

def compatible {N : DAG V R S} (A : Tracks N) (tag : R → Tag) (p : V → Option S) :=
  ∀ r d, reversal A tag r = some d →
    ∀ b, p (N.head r) = some d ∨ p (N.parent r b) ≠ some d

def edgeClauses [Fintype S] (N : DAG V R S) (p : V → Option S)
    (v : V) (reverseAt : Option S) : ℕ :=
  match N.ordinary v with
  | none => 0
  | some u =>
    match reverseAt with
    | none => backward (p u) (p v)
    | some d => directed (p u) (p v) d

def reticClauses [Fintype S] {N : DAG V R S} (A : Tracks N) (tag : R → Tag)
    (p : V → Option S) (r : R) :=
  match anchor A r with
  | none => backward (p (N.parent r (tag r).1)) (p (N.head r))
  | some d =>
    baseClause (p (N.parent r false)) (p (N.parent r true)) d +
    support (p (N.head r)) (p (N.parent r (tag r).1)) d

def extraArcs [Fintype V] [Fintype R] {N : DAG V R S} (A : Tracks N) :=
  (univ.biUnion A.edges)ᶜ

def taggedCost [Fintype S] {N : DAG V R S} (A : Tracks N) (tag : R → Tag)
    (p : V → Option S) (r : R) :=
  (∑ v ∈ A.edges r, edgeClauses N p v (reversal A tag r)) + reticClauses A tag p r

def soft [Fintype V] [Fintype R] [Fintype S] {N : DAG V R S} (A : Tracks N)
    (tag : R → Tag) (p : V → Option S) :=
  (∑ v ∈ extraArcs A, edgeClauses N p v none) + ∑ r, taggedCost A tag p r

def exceptional [Fintype R] {N : DAG V R S} (A : Tracks N) (x : V → S) :=
  univ.filter fun r => anchor A r ≠ some (x (N.head r))

def unanchored [Fintype R] {N : DAG V R S} (A : Tracks N) :=
  univ.filter fun r => anchor A r = none

def goodTag {N : DAG V R S} (A : Tracks N) (x : V → S) (r : R) : Tag :=
  let a := x (N.parent r false)
  let b := x (N.parent r true)
  (decide (x (N.head r) ≠ a),
    decide (anchor A r ≠ some a ∧ anchor A r ≠ some b))

def universalTags (T : Finset (R → Tag)) (k : ℕ) :=
  ∀ A : Finset R, A.card ≤ k → ∀ g : R → Tag, ∃ t ∈ T, ∀ r ∈ A, t r = g r

def rebate {N : DAG V R S} (A : Tracks N) (tag : R → Tag)
    (p : V → Option S) (r : R) : ℕ :=
  match reversal A tag r with
  | none => 0
  | some d => 1 - flag (p (N.head r)) d

def full (x : V → S) (v : V) := some (x v)

def oneSide {N : DAG V R S} (A : Tracks N) (guess : R → Bool)
    (sideBit : Bool) (r : R) : Tag :=
  (if anchor A r = none then guess r else sideBit,false)

def misses {N : DAG V R S} (A : Tracks N) (x : V → S) (r : R) : ℕ :=
  match anchor A r with
  | none => 0
  | some d => edit (x (N.head r)) d

def dead (N : DAG V R S) (v : V) :=
  N.fixed v = none ∧ ∀ w, N.ordinary w ≠ some v

def reachTip (N : DAG V R S) (r : R) :=
  ∃ w B s, Route N.ordinary (N.head r) w B ∧ N.fixed w = some s

def noTaxon [Fintype R] (N : DAG V R S) :=
  univ.filter fun r => ¬reachTip N r

def partialFlags (X : V → S → Bool) :=
  ∀ v a b, a ≠ b → X v a = false ∨ X v b = false

def twoClause (a b : Bool) : ℕ := if a || b then 0 else 1

end
end CoverTransfer
