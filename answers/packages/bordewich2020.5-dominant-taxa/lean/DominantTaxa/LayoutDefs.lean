module

public import DominantTaxa.Defs

@[expose] public section
namespace DominantTaxa

noncomputable section

open Finset

/-- Sides are numbered in topological order. Positions on one side
increase from the tail of the arc toward its head. -/
structure Template where
  permit : Table
  symm : ∀ i j k, permit i j k → permit j i k
  diagonal : ∀ i, permit i i i
  order : ∀ i j, permit i j i → i ≤ j

def Accept (M : Template) (s o : ℕ → ℕ) (x y z : ℕ) : Prop :=
  M.permit (s x) (s y) (s z) ∧
  (s x = s z → o z < o x) ∧ (s y = s z → o z < o y)

def Fits (P : Table) (X : Nodes) (M : Template) (s o : ℕ → ℕ) : Prop :=
  (∀ x ∈ X, ∀ y ∈ X, s x = s y → o x = o y → x = y) ∧
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, P x y z → Accept M s o x y z

def Bottom (X : Nodes) (s o f : ℕ → ℕ) : Prop :=
  ∀ x ∈ X, f (s x) ∈ X ∧ s (f (s x)) = s x ∧ o x ≤ o (f (s x))

def AnchorCandidate (P : Table) (X : Nodes) (x b : ℕ) : Prop :=
  ∀ z ∈ X, ¬ P x z b

def copySide (s : ℕ → ℕ) (a t x : ℕ) := if x = t then s a else s x

def copyPosition (o : ℕ → ℕ) (a t x : ℕ) := if x = t then 2*o a+1 else 2*o x

/-- In the augmented table, t immediately follows a in its ordered path.
The retained later member b is used on rows containing both a and t. -/
structure InsertRows (P Q : Table) (X : Nodes) (a b t : ℕ) : Prop where
  old : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, Q x y z → P x y z
  external : ∀ x ∈ X, ∀ y ∈ X, x ≠ a → y ≠ a →
    (Q t x y → P a x y) ∧ (Q x y t → P x y a)
  close : ∀ z ∈ X, Q a t z → P a b z
  first : ∀ z ∈ X, Q t z a → z = b ∨ P b z a
  last : ∀ z ∈ X, ¬Q a z t

def Follow (P : Table) (X : Nodes) (a b : ℕ) : Prop :=
  a ≠ b ∧ AnchorCandidate P X a b ∧
  ∀ x ∈ X, ∀ y ∈ X, x ≠ a → x ≠ b → y ≠ a → y ≠ b →
    (P a x y ↔ P b x y) ∧ (P x y a ↔ P x y b)

def ReflectsAt {X : Nodes} (N : Network X) (P : Table) (x : ℕ) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, x ≠ u → x ≠ v → u ≠ v →
    (displays N x u v → P x u v) ∧ (displays N u v x → P u v x)

def Covers {X : Nodes} (N : Network X) (P : Table) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, P a b c → displays N a b c

end

end DominantTaxa
