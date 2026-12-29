module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace BackboneDegree

/-- Ordered encoding of a rooted binary tree. Canonical child order below
removes plane multiplicities. An outgroup pendant gives an unrooted tree. -/
inductive Shape (α : Type) where
  | tip (a : α)
  | fork (left right : Shape α)
deriving DecidableEq

def Shape.labels {α : Type} : Shape α → List α
  | .tip a => [a]
  | .fork l r => l.labels ++ r.labels

def Shape.clades {α : Type} [DecidableEq α] : Shape α → List (Finset α)
  | .tip a => [{a}]
  | .fork l r => (l.labels ++ r.labels).toFinset :: (l.clades ++ r.clades)

def Shape.ordered {α : Type} (key : α → Nat) : Shape α → Prop
  | .tip _ => True
  | .fork l r => l.ordered key ∧ r.ordered key ∧
      ∃ a ∈ l.labels, ∀ b ∈ r.labels, key a < key b

def Topology {α : Type} [DecidableEq α] (key : α → Nat) (s : Finset α) (t : Shape α) : Prop :=
  t.labels.Nodup ∧ t.labels.toFinset = s ∧ t.ordered key

/-- A path names each vertex. Prepending a child bit restricts a labelling to that child. -/
def agrees {α σ : Type} (c : α → σ) : Shape α → (List Bool → σ) → Prop
  | .tip a, f => f [] = c a
  | .fork l r, f => agrees c l (fun p => f (false :: p)) ∧ agrees c r (fun p => f (true :: p))

def changes {α σ : Type} [DecidableEq σ] : Shape α → (List Bool → σ) → Nat
  | .tip _, _ => 0
  | .fork l r, f => (if f [] = f [false] then 0 else 1) +
      (if f [] = f [true] then 0 else 1) +
      changes l (fun p => f (false :: p)) + changes r (fun p => f (true :: p))

def Convex {n r : Nat} (c : Fin n → Fin r) (o : Fin n) (t : Shape (Fin n)) : Prop :=
  let full := Shape.fork (.tip o) t
  ∃ f, agrees c full f ∧ changes full f + 1 = (Finset.univ.image c).card

def Allowed {n k r : Nat} (C : Fin k → Fin n → Fin r) (s : Finset (Fin n)) : Prop :=
  ∀ j, ((s.image (C j)) ∩ ((Finset.univ \ s).image (C j))).card ≤ 1

def Laminar {α : Type} [DecidableEq α] (H : Finset (Finset α)) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b

/-- Orient all original two-state columns away from the outgroup. -/
def backbone {n k r : Nat} (C : Fin k → Fin n → Fin r) (o : Fin n) : Finset (Finset (Fin n)) :=
  let away := Finset.univ.erase o
  let two := Finset.univ.filter fun j => (Finset.univ.image (C j)).card = 2
  insert away ((away.image fun x => {x}) ∪ (two.image fun j =>
    Finset.univ.filter fun x => C j x ≠ C j o))

def children {α : Type} [DecidableEq α] (H : Finset (Finset α)) (h : Finset α) : Finset (Finset α) := by
  classical
  exact H.filter fun u => u ⊂ h ∧ ¬∃ v ∈ H, u ⊂ v ∧ v ⊂ h

def LocalKey {n : Nat} (u : Finset (Fin n)) : Nat :=
  (u.toList.map Fin.val).foldl min n

noncomputable def countShapes {α : Type} [DecidableEq α] (key : α → Nat)
    (s : Finset α) (permitted : Finset α → Prop) : Nat :=
  Nat.card {t : Shape α // Topology key s t ∧ ∀ a ∈ t.clades, permitted a}

noncomputable def localCount {n k r : Nat} (C : Fin k → Fin n → Fin r)
    (H : Finset (Finset (Fin n))) (h : Finset (Fin n)) : Nat :=
  countShapes LocalKey (children H h) (fun a => Allowed C (a.biUnion id))

noncomputable def globalCount {n k r : Nat} (C : Fin k → Fin n → Fin r) (o : Fin n) : Nat :=
  Nat.card {t : Shape (Fin n) // Topology Fin.val (Finset.univ.erase o) t ∧ ∀ j, Convex (C j) o t}

def Divides {α : Type} [DecidableEq α] (a s : Finset α) : Prop :=
  (a ∩ s).Nonempty ∧ (s \ a).Nonempty

/-- A fan stores each reference/member pair as a two-port set. -/
def fan {α : Type} [DecidableEq α] (a : α) (s : Finset α) : Finset (Finset α) :=
  (s.erase a).image fun b => {a, b}

def Shape.replace {α β : Type} (f : α → Shape β) : Shape α → Shape β
  | .tip x => f x
  | .fork l r => .fork (l.replace f) (r.replace f)

/-- Recursive assembly. One port tree at every cluster chooses the arrangement
of its children. The outgroup supplies the excluded parent port. -/
inductive Assembles {n : Nat} (H : Finset (Finset (Fin n)))
    (pieces : Finset (Fin n) → Shape (Finset (Fin n))) :
    Finset (Fin n) → Shape (Fin n) → Prop where
  | leaf (x : Fin n) : Assembles H pieces {x} (.tip x)
  | branch (h : Finset (Fin n)) (hh : h ∈ H) (hs : 1 < h.card)
      (sub : Finset (Fin n) → Shape (Fin n))
      (ih : ∀ b ∈ children H h, Assembles H pieces b (sub b)) :
      Assembles H pieces h ((pieces h).replace sub)

/-- The exponential part of the word-operation envelope at one local tree. -/
def tableWork (d : Nat) := d ^ 4 * 2 ^ d + 3 ^ d

open scoped Classical
open Finset
variable {n k r : ℕ} {α : Type} [DecidableEq α]

/-- A state crosses a cut if some pair in that state is separated. -/
def crosses (c : Fin n → Fin r) (s : Finset (Fin n)) : Finset (Fin r) :=
  (s.image c) ∩ ((univ \ s).image c)

def permits (C : Fin k → Fin n → Fin r) (J : Finset (Fin k)) (s : Finset (Fin n)) : Prop :=
  ∀ j ∈ J, (crosses (C j) s).card ≤ 1

def spans (L : Finset (Finset (Fin n))) (D : Finset (Fin n)) : Prop :=
  ∀ x, ∃ y ∈ D, ∀ s ∈ L, x ∈ s ↔ y ∈ s

def part (L : Finset (Finset (Fin n))) (c : Fin n → Fin r) (a : Fin r) :=
  L.filter fun s => crosses c s ⊆ {a}

def potential (r d : ℕ) := 2 * (d - r) - 1

def cap (r : ℕ) := min (2^r) (r^4)

def limit (r d : ℕ) := cap r + (1 + r * cap r) * potential r d

def treeOK (key : α → ℕ) (s : Finset α) (P : Finset α → Prop) (t : Shape α) : Prop :=
  Topology key s t ∧ ∀ a ∈ t.clades, P a

def viable (C : Fin k → Fin n → Fin r) (s : Finset (Fin n)) :=
  ∃ t, treeOK Fin.val s (Allowed C) t

def indexed (C : Fin k → Fin n → Fin r) (s : Finset (Fin n)) : Prop :=
  s.card = 1 ∨ ∃ j, crosses (C j) s = ∅

def aligns (C : Fin k → Fin n → Fin r) (s u : Finset (Fin n)) : Prop :=
  ∀ j, crosses (C j) u ⊆ crosses (C j) s

def component (C : Fin k → Fin n → Fin r) (s u : Finset (Fin n)) : Prop :=
  u ⊆ s ∧ u.Nonempty ∧ aligns C s u ∧ ∀ v ⊂ u, v.Nonempty → ¬aligns C s v

def restOK (C : Fin k → Fin n → Fin r) (s : Finset (Fin n)) : Prop :=
  Allowed C s ∧ if indexed C s then viable C s
    else ∀ u, component C s u → indexed C u ∧ viable C u

end BackboneDegree
