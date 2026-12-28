module

public import GalledMinors.Defs
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Lattice.Nat

@[expose] public section
namespace GalledMinors

noncomputable section

/-- A nonempty bag tree assembled by joining disjoint trees at designated bags.
Equal bags can occur at different nodes. -/
inductive Bags (V : Type) where
  | tip (b : Finset V)
  | splice (l r : Bags V) (b c : Finset V)

def occurs {V : Type} : Bags V → Finset V → Prop
  | .tip b, u => b = u
  | .splice l r _ _, u => occurs l u ∨ occurs r u

def hit {V : Type} (t : Bags V) (P : Finset V → Prop) : Prop :=
  ∃ b, occurs t b ∧ P b

def runs {V : Type} : Bags V → (Finset V → Prop) → Prop
  | .tip _, _ => True
  | .splice l r b c, P =>
      runs l P ∧ runs r P ∧ (hit l P → hit r P → P b ∧ P c)

def linked {V : Type} : Bags V → Prop
  | .tip _ => True
  | .splice l r b c => linked l ∧ linked r ∧ occurs l b ∧ occurs r c

def patch {V : Type} (f : Finset V → Finset V) : Bags V → Bags V
  | .tip b => .tip (f b)
  | .splice l r b c => .splice (patch f l) (patch f r) (f b) (f c)

def meets {V : Type} (S : Set V) (b : Finset V) : Prop :=
  ∃ v, v ∈ S ∧ v ∈ b

def pairBag {V : Type} (t : Bags V) (u v : V) : Prop :=
  ∃ b, occurs t b ∧ u ∈ b ∧ v ∈ b

structure Ready {V : Type} (t : Bags V) (k : ℕ) : Prop where
  join : linked t
  run : ∀ v, runs t (fun b => v ∈ b)
  size : ∀ b, occurs t b → b.card ≤ k+1

def Width {V : Type} (R : V → V → Prop) (k : ℕ) : Prop :=
  ∃ t : Bags V, Ready t k ∧ (∀ v, hit t (fun b => v ∈ b)) ∧
    ∀ u v, R u v → pairBag t u v

def treewidth {V : Type} (R : V → V → Prop) : ℕ := sInf {k | Width R k}

def restricted {V : Type} (D : V → Prop) (b : Finset V) : Finset V := by
  classical
  exact b.filter D

/-- Contract r onto p, retaining only the vertices outside D and the image of r. -/
def squeeze {V : Type} (D : V → Prop) (r p : V) (b : Finset V) : Finset V := by
  classical
  exact (b.filter (fun x => ¬D x ∨ x = r)).image (fun x => if x = r then p else x)

/-- The three-vertex attachment bag and the two restricted decompositions. -/
def tripod {V : Type} (p q r : V) : Finset V := by
  classical
  exact {p,q,r}

def retrofit {V : Type} (t : Bags V) (D : V → Prop)
    (p q r : V) (u v : Finset V) : Bags V :=
  .splice (.splice (patch (squeeze D r p) t) (.tip (tripod p q r))
    (squeeze D r p u) (tripod p q r))
    (patch (restricted D) t) (tripod p q r) (restricted D v)

end

end GalledMinors
