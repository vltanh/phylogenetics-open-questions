module
public import Mathlib

noncomputable section

public section
namespace BackboneDegree

/-- Ordered encoding of a rooted binary tree. Canonical child order below
removes plane multiplicities; an additional outgroup pendant gives an unrooted tree. -/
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

end BackboneDegree

namespace BackboneDegreeChallenge
open BackboneDegree

theorem binary_edge_criterion {n r : Nat} (o : Fin n) (c : Fin n → Fin r)
    (t : Shape (Fin n)) (ht : Topology Fin.val (Finset.univ.erase o) t) :
    Convex c o t ↔ ∀ a ∈ t.clades, Allowed (k := 1) (fun _ => c) a := by
  sorry

theorem reject_crossing {n k r : Nat} (hn : 3 ≤ n) (C : Fin k → Fin n → Fin r) (o : Fin n)
    (h : ¬Laminar (backbone C o) ∨ ∃ a ∈ backbone C o, ¬Allowed C a) :
    globalCount C o = 0 := by
  sorry

theorem factor_refinements {n k r : Nat} (hn : 3 ≤ n) (C : Fin k → Fin n → Fin r) (o : Fin n)
    (hL : Laminar (backbone C o)) (hA : ∀ a ∈ backbone C o, Allowed C a) :
    globalCount C o =
      ∏ a ∈ (backbone C o).filter (fun a => 1 < a.card), localCount C (backbone C o) a := by
  sorry

theorem assemble_witness {n k r : Nat} (hn : 3 ≤ n) (C : Fin k → Fin n → Fin r) (o : Fin n)
    (hL : Laminar (backbone C o)) (hA : ∀ a ∈ backbone C o, Allowed C a)
    (pieces : Finset (Fin n) → Shape (Finset (Fin n)))
    (hp : ∀ h ∈ backbone C o, 1 < h.card →
      Topology LocalKey (children (backbone C o) h) (pieces h) ∧
      ∀ a ∈ (pieces h).clades, Allowed C (a.biUnion id)) :
    ∃ t, Assembles (backbone C o) pieces (Finset.univ.erase o) t ∧
      Topology Fin.val (Finset.univ.erase o) t ∧ ∀ j, Convex (C j) o t := by
  sorry

theorem fans_detect_cut {α : Type} [DecidableEq α] (side p q : Finset α) (a b : α)
    (ha : a ∈ p) (hb : b ∈ q) :
    Divides side p ∧ Divides side q ↔
      ∃ e ∈ fan a p, ∃ f ∈ fan b q, Divides side e ∧ Divides side f := by
  sorry

theorem count_forks {α : Type} [DecidableEq α] (key : α → Nat) (s : Finset α)
    (P : Finset α → Prop) (a : α) (ha : a ∈ s) (hn : 1 < s.card)
    (hk : Set.InjOn key (s : Set α)) (hp : P s) :
    countShapes key s P = ∑ u ∈ s.powerset.filter (fun u => a ∈ u ∧ u ≠ s),
      countShapes key u P * countShapes key (s \ u) P := by
  sorry

theorem local_work_bound : ∃ c : Nat, ∀ d : Nat, tableWork d ≤ c * 3 ^ d := by
  sorry

theorem degree_alphabet_bound : ∃ c : Nat, ∀ r n k : Nat, 2 ≤ r → 1 ≤ n → 1 ≤ k →
    ∀ ds : List Nat, ds.length ≤ n → (∀ d ∈ ds, d ≤ r) →
      n ^ 2 * k + (ds.map (fun d => 3 ^ d)).sum ≤ c * (r ^ (r - 2)) * n ^ 2 * k := by
  sorry

end BackboneDegreeChallenge
