module

public import Mathlib

@[expose] public noncomputable section

namespace GallConsensus

open Finset

abbrev GroupSet := Finset ℕ

inductive Place
  | cluster (S : GroupSet)
  | chain (S H R : GroupSet) (incoming : Bool)
  deriving DecidableEq

inductive Plan
  | stop
  | take (B : GroupSet) (first rest : Plan)

inductive View
  | split (sides : Finset GroupSet)
  | cycle (hybrid opposite : GroupSet)
  deriving DecidableEq

def moves : Place → Finset GroupSet
  | .cluster S => S.powerset.filter (fun B => B.Nonempty ∧ B ≠ S)
  | .chain _ _ R b => R.powerset.filter (fun B => B.Nonempty ∨ b = true)

def capacity : Place → ℕ
  | .cluster S => 3*S.card
  | .chain _ _ R b => 3*R.card + b.toNat + 1

def follow : Place → GroupSet → Place
  | .cluster S, H => .chain S H (S \ H) true
  | .chain S H R b, B => .chain S H (R \ B) (if B = ∅ then false else b)

def coherent : Place → Prop
  | .cluster _ => True
  | .chain S H R _ => H ⊆ S ∧ R ⊆ S \ H

inductive Permitted : Place → Plan → Prop
  | stop {s : Place} (h : ¬(moves s).Nonempty) : Permitted s .stop
  | take {s : Place} {B : GroupSet} {f r : Plan} (h : B ∈ moves s)
      (hf : Permitted (.cluster B) f) (hr : Permitted (follow s B) r) :
      Permitted s (.take B f r)

def pending (Q S R : GroupSet) (b : Bool) :=
  (Q ∩ R).card + if b then (Q \ S).card else 0

def eligible (Q : GroupSet) : Place → Prop
  | .cluster S => 3 ≤ (Q ∩ S).card
  | .chain S H R b => 3 ≤ (Q ∩ S).card ∧ (Q ∩ H).card ≤ 1 ∧
      3 ≤ (Q ∩ H).card + pending Q S R b

def owner (Q : GroupSet) (s : Place) (B : GroupSet) :=
  eligible Q s ∧ ¬eligible Q (.cluster B) ∧ ¬eligible Q (follow s B)

def hits (Q S B : GroupSet) := if B = ∅ then Q \ S else Q ∩ B

def suffixSet (Q S R B : GroupSet) (b : Bool) :=
  (Q ∩ (R \ B)) ∪ (if B ≠ ∅ ∧ b then Q \ S else ∅)

def splitView (Q A : GroupSet) := View.split {A, Q \ A}

def call (Q : GroupSet) : Place → GroupSet → View
  | .cluster _, H => splitView Q (Q ∩ H)
  | .chain S H R b, B =>
      if (hits Q S B).card = 2 then splitView Q (hits Q S B)
      else if (Q ∩ H).card = 1 then .cycle (Q ∩ H) (hits Q S B)
      else splitView Q (suffixSet Q S R B b)

def wellFormed (Q : GroupSet) : View → Prop
  | .split sides => ∃ A ⊆ Q, A.card = 2 ∧ sides = {A,Q \ A}
  | .cycle H M => H ⊆ Q ∧ M ⊆ Q ∧ H.card = 1 ∧ M.card = 1 ∧ Disjoint H M

open scoped Classical

def localView (Q : GroupSet) (s : Place) (B : GroupSet) : List View :=
  if owner Q s B then [call Q s B] else []

def views (Q : GroupSet) : Place → Plan → List View
  | _, .stop => []
  | s, .take B f r => localView Q s B ++ views Q (.cluster B) f ++ views Q (follow s B) r

abbrev Penalty := GroupSet → View → ℕ

def viewScore (C : Penalty) (Q : GroupSet) (vs : List View) := (vs.map (C Q)).sum

def nodeScore (X : GroupSet) (C : Penalty) (s : Place) (B : GroupSet) :=
  ∑ Q ∈ X.powersetCard 4, viewScore C Q (localView Q s B)

def planScore (X : GroupSet) (C : Penalty) (s : Place) (t : Plan) :=
  ∑ Q ∈ X.powersetCard 4, viewScore C Q (views Q s t)

def optimum (X : GroupSet) (C : Penalty) : ℕ → Place → ℕ
  | 0, _ => 0
  | k+1, s => if h : (moves s).Nonempty then
      (moves s).inf' h fun B => nodeScore X C s B + optimum X C k (.cluster B) +
        optimum X C k (follow s B)
    else 0

def firstPlace (X : GroupSet) (x : ℕ) := Place.cluster (X.erase x)

def consensusValue (X : GroupSet) (C : Penalty) (hx : X.Nonempty) :=
  X.inf' hx fun x => optimum X C (3*X.card) (firstPlace X x)

def frequencyLoss (counts : Penalty) (total : GroupSet → ℕ) : Penalty :=
  fun Q v => total Q - counts Q v

def winner (X : GroupSet) (C : Penalty) (x : ℕ) (t : Plan) :=
  x ∈ X ∧ Permitted (firstPlace X x) t ∧ ∀ y ∈ X, ∀ u, Permitted (firstPlace X y) u →
    planScore X C (firstPlace X x) t ≤ planScore X C (firstPlace X y) u

/-- Additional votes for a single view leave matching plans at their initial cost. -/
def support (C : Penalty) (Q : GroupSet) (v : View) (m : ℕ) : Penalty :=
  fun R w => C R w + if R = Q ∧ w ≠ v then m else 0

def bestFor (X : GroupSet) (C : Penalty) (Q : GroupSet) (v : View) (d : ℕ) :=
  (∃ x ∈ X, ∃ t, Permitted (firstPlace X x) t ∧ views Q (firstPlace X x) t = [v] ∧
    planScore X C (firstPlace X x) t = d) ∧
  ∀ x ∈ X, ∀ t, Permitted (firstPlace X x) t → views Q (firstPlace X x) t = [v] →
    d ≤ planScore X C (firstPlace X x) t

/-- Pointwise cost bounds valid for any insertion of m unit observations. -/
def increase (X : GroupSet) (C D : Penalty) (m : ℕ) :=
  ∀ x ∈ X, ∀ t, Permitted (firstPlace X x) t →
    planScore X C (firstPlace X x) t ≤ planScore X D (firstPlace X x) t ∧
    planScore X D (firstPlace X x) t ≤ planScore X C (firstPlace X x) t + m

def inside (X : GroupSet) (C : Penalty) (s : Place) := optimum X C (capacity s) s

/-- A root-to-state path pays for each parent choice and its other child. -/
inductive Outside (X : GroupSet) (C : Penalty) : Place → ℕ → Prop
  | start {x : ℕ} (hx : x ∈ X) : Outside X C (firstPlace X x) 0
  | left {s : Place} {o : ℕ} {B : GroupSet} (h : Outside X C s o) (hb : B ∈ moves s) :
    Outside X C (.cluster B) (o + nodeScore X C s B + inside X C (follow s B))
  | right {s : Place} {o : ℕ} {B : GroupSet} (h : Outside X C s o) (hb : B ∈ moves s) :
    Outside X C (follow s B) (o + nodeScore X C s B + inside X C (.cluster B))

def viaCharge (X : GroupSet) (C : Penalty) (Q : GroupSet) (v : View) (k : ℕ) :=
  ∃ s o B, Outside X C s o ∧ B ∈ moves s ∧ v ∈ localView Q s B ∧
    o + nodeScore X C s B + inside X C (.cluster B) + inside X C (follow s B) ≤ k

end GallConsensus
