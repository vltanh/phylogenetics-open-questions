module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Max

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphism

/-- A branch-order comparison needs just the least label in each branch. -/
def leastPort (labels : Finset ℕ) (h : labels.Nonempty) : ℕ := labels.min' h

/-- Direction signs for traversing a compressed edge in the opposite order. -/
def reverseSigns (word : List ℤ) : List ℤ := word.reverse.map Neg.neg

/-- Permutation bound for a single compressed connected cubic core. -/
def branchingBound (vertices : ℕ) : ℕ := 6 * vertices * 2 ^ (vertices - 1)

/-- Multiplicities of undirected edges and outgoing arcs, respectively. -/
abbrev Weight := ℕ × ℕ

/-- An ordered table. A mixed graph uses a symmetric first coordinate. -/
structure Table (V C : Type) where
  label : V → C
  edge : V → V → Weight

variable {V W C : Type}

/-- All vertex bijections respecting colours and ordered multiplicities. -/
abbrev Iso (G : Table V C) (H : Table W C) :=
  {e : V ≃ W // (∀ x, G.label x = H.label (e x)) ∧
    ∀ x y, G.edge x y = H.edge (e x) (e y)}

def Adj (G : Table V C) (x y : V) : Prop :=
  G.edge x y ≠ (0, 0) ∨ G.edge y x ≠ (0, 0)

/-- Every nontrivial partition has a crossing edge. -/
def Connected (G : Table V C) : Prop :=
  ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → ∃ u ∈ S, ∃ v ∉ S, Adj G u v

/-- A side with just one crossing pair. -/
structure Side (G : Table V C) (S : Set V) (x y : V) : Prop where
  inside : x ∈ S
  outside : y ∉ S
  unique : ∀ u ∈ S, ∀ v ∉ S, Adj G u v → u = x ∧ v = y

abbrev Network (V : Type) := Table V (Option ℕ)

/-- An undirected bridge oriented away from a chosen taxon `a`. -/
structure Bridge (G : Network V) (a : V) (S : Set V) (x y : V) : Prop extends Side G S x y where
  away : a ∉ S
  forward : G.edge x y = (1, 0)
  backward : G.edge y x = (1, 0)

def taxa (G : Network V) (S : Set V) : Set ℕ :=
  {i | ∃ x ∈ S, G.label x = some i}

/-- The extra vertex may be on the source side of every taxon-free bridge. -/
structure Proper (G : Network V) (a : V) : Prop where
  connected : Connected G
  anchor : G.label a = some 0
  unique : ∀ x y i, G.label x = some i → G.label y = some i → x = y
  pole : ∃ p : V, ∀ S x y, Bridge G a S x y → taxa G S = ∅ → p ∈ S

abbrev Key := ℕ × Set ℕ

noncomputable def key (G : Network V) (S : Set V) : Key :=
  (S.ncard, taxa G S)

/-- Each vertex records the oriented bridge sides containing it. -/
def place (G : Network V) (a v : V) : Set Key :=
  {k | ∃ S x y, Bridge G a S x y ∧ key G S = k ∧ v ∈ S}

/-- Bridge markers distinguish the two endpoints. -/
def pins (G : Network V) (a v : V) : Set (Key × Bool) :=
  {p | ∃ S x y, Bridge G a S x y ∧ key G S = p.1 ∧ v = if p.2 then x else y}

abbrev Mark := Option ℕ × Set (Key × Bool)

abbrev Part (G : Network V) (a : V) (i : Set Key) := {v : V // place G a v = i}

def blob (G : Network V) (a : V) (i : Set Key) : Table (Part G a i) Mark where
  label v := (G.label v.val, pins G a v.val)
  edge u v := G.edge u.val v.val

/-- Occupied positions on either side of the comparison. -/
abbrev Positions (G : Network V) (H : Network W) (a : V) (b : W) :=
  Set.range (Sum.elim (place G a) (place H b))

abbrev Matches (G : Network V) (H : Network W) (a : V) (b : W)
    (i : Positions G H a b) :=
  Iso (blob G a i.val) (blob H b i.val)

end BlobIsomorphism
