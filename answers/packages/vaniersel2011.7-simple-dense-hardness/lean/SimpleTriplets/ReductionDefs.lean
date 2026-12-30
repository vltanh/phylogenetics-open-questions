module

public import SimpleTriplets.Defs
import all SimpleTriplets.Defs

@[expose] public section

namespace SimpleTriplets
open Finset

structure Pair (a b : Tree) : Prop where
  left : a.valid
  right : b.valid
  eq : a.labels = b.labels

/-- Every shared clade of size at least two contains the marked leaf. -/
structure Marked (a b : Tree) (z : ℕ) : Prop extends Pair a b where
  tag : z ∈ a.labels
  through : ∀ C ∈ a.clades ∩ b.clades, z ∉ C → C.card ≤ 1

def Tree.graft (t : Tree) (z : ℕ) (d : Tree) : Tree :=
  match t with
  | .leaf w => if w = z then d else .leaf w
  | .fork a b => .fork (graft a z d) (graft b z d)

def Tree.out (x : ℕ) (a : Tree) := Tree.fork (.leaf x) a
def Tree.augment (x z : ℕ) (a : Tree) := a.graft z (.out x (.leaf z))

def Trace (a : Tree) (S C : Taxa) : Prop := ∃ D ∈ a.clades, D ∩ S = C

/-- A common cherry after restricting both trees to S. -/
def Free (a b : Tree) (S : Taxa) (w : ℕ) : Prop :=
  ∃ C : Taxa, C.card = 2 ∧ w ∈ C ∧ Trace a S C ∧ Trace b S C

abbrev Cost := Tree → Tree → Taxa → ℕ

def ordered (s : Cost) (a b : Tree) := s a b a.labels

def FitsFeasible (a b : Tree) (k : ℕ) :=
  ∃ N, Fits N a.labels (Data a b) ∧ Rank N ≤ k

/-- Standard properties of hybridization number on restricted tree pairs. -/
structure CostLaws (s : Cost) : Prop where
  unit : ∀ {a b}, Pair a b → ∀ {X : Taxa}, X ⊆ a.labels → X.card = 1 → s a b X = 0
  mono : ∀ {a b}, Pair a b → ∀ {X Y : Taxa}, X.Nonempty → X ⊆ Y → Y ⊆ a.labels →
    s a b X ≤ s a b Y
  lift : ∀ {a b}, Pair a b → ∀ {S : Taxa}, S ⊆ a.labels → 2 ≤ S.card →
    ∀ w ∈ S, s a b S ≤ s a b (S.erase w) + 1
  prune : ∀ {a b}, Pair a b → ∀ {S : Taxa}, S ⊆ a.labels → 2 ≤ S.card →
    ∃ w ∈ S, (Free a b S w ∧ s a b S = s a b (S.erase w)) ∨
      s a b (S.erase w) + 1 ≤ s a b S
  cherry : ∀ {a b}, Pair a b → ∀ {S : Taxa}, S ⊆ a.labels → ∀ {w}, Free a b S w →
    s a b (S.erase w) = s a b S
  restrict_eq : ∀ {a b c d}, Pair a b → Pair c d → c.labels ⊆ a.labels →
    (∀ C : Taxa, C.Nonempty → (Trace a c.labels C ↔ C ∈ c.clades)) →
    (∀ C : Taxa, C.Nonempty → (Trace b c.labels C ↔ C ∈ d.clades)) →
    s a b c.labels = ordered s c d
  out : ∀ {a b}, Pair a b → ∀ {y}, y ∉ a.labels →
    ordered s (a.out y) (b.out y) = ordered s a b
  graft : ∀ {a b c d z}, Pair a b → Pair c d → z ∈ a.labels → z ∈ c.labels →
    a.labels ∩ c.labels = {z} →
    ordered s (a.graft z c) (b.graft z d) = ordered s a b + ordered s c d
  split : ∀ {a b}, Pair a b → ∀ C ∈ a.clades ∩ b.clades, 2 ≤ C.card → C ⊂ a.labels →
    ∃ u v g h, Pair u v ∧ Pair g h ∧ u.labels.card = C.card ∧
      g.labels.card + C.card = a.labels.card + 1 ∧
      ordered s a b = ordered s u v + ordered s g h
  rename : ∀ {a b}, Pair a b → NoSharedCluster a b → ∀ (z : ℕ) (F : Taxa),
    ∃ c d, Pair c d ∧ NoSharedCluster c d ∧ c.labels.card = a.labels.card ∧
      z ∈ c.labels ∧ Disjoint (c.labels.erase z) F ∧ ordered s c d = ordered s a b

/-- Equality of the threshold optima for displaying trees and fitting their triplets. -/
structure Optima (s : Cost) : Prop where
  display : ∀ {a b}, Pair a b → Opt (HybridFeasible a b) (ordered s a b)
  triplet : ∀ {a b}, Pair a b → 3 ≤ a.labels.card →
    Opt (FitsFeasible a b) (ordered s a b)

end SimpleTriplets
