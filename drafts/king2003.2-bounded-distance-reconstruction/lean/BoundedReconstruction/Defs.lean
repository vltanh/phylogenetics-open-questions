import Mathlib

/-!
Finite rooted weighted trees, encoded by their ancestor order.

The order is a meet-semilattice, the ancestors of each vertex form a chain,
and the real depth strictly increases along strict ancestry.  An order cover
is an original edge.  This is the usual finite weighted-tree representation,
not an assumption of any covering or reconstruction conclusion.  The set L
of original labelled leaves is supplied separately: when the root is itself
a taxon, it belongs to L even though it is not a maximal order element.
-/

-- BEGIN SHARED DEFINITIONS
namespace BoundedReconstruction

variable {V : Type*} [SemilatticeInf V] [OrderBot V]

structure RootedTree (V : Type*) [SemilatticeInf V] [OrderBot V] where
  depth : V → ℝ
  depth_bot : depth ⊥ = 0
  depth_strict : StrictMono depth
  ancestors_linear : ∀ {x y z : V}, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x

def RootedTree.dist (T : RootedTree V) (x y : V) : ℝ :=
  T.depth x + T.depth y - 2 * T.depth (x ⊓ y)

def Edge (u v : V) : Prop := u < v ∧ ∀ z : V, u < z → z < v → False

def Covers (T : RootedTree V) (L : Set V) (C : Finset V) (r : ℝ) : Prop :=
  ∀ a ∈ L, ∃ c ∈ C, T.dist a c ≤ r

/-- The downward-oriented part of the original edge-depth bound.
Applying the theorem after rooting at an arbitrary original vertex covers
each of the two orientations of every original or induced edge. -/
def DepthBound (T : RootedTree V) (L : Set V) (g : ℝ) : Prop :=
  ∀ u v, Edge u v → ∃ a ∈ L, v ≤ a ∧ T.depth a - T.depth u ≤ g

/-- Vertices in the center hull when the root is a center. -/
def InHull (C : Finset V) (v : V) : Prop := ∃ c ∈ C, v ≤ c

def Projection (C : Finset V) (s p : V) : Prop :=
  p ≤ s ∧ (∃ c ∈ C, p = s ⊓ c) ∧ ∀ c ∈ C, s ⊓ c ≤ p

def height (T : RootedTree V) (s p : V) : ℝ := T.depth s - T.depth p

/-- Three-point score with the root as the assigned covering center. -/
noncomputable def score (T : RootedTree V) (s x : V) : ℝ :=
  (T.dist s ⊥ + T.dist s x - T.dist ⊥ x) / 2

noncomputable def boundedOracle (T : RootedTree V) (τ : ℝ) (s t : V) : Option ℝ :=
  if T.dist s t ≤ τ then some (T.dist s t) else none

noncomputable def reassembledDistance (T : RootedTree V) (P : V → V)
    (inside : V → V → ℝ) (s t : V) : ℝ := by
  classical
  exact if P s = P t then inside s t
    else height T s (P s) + T.dist (P s) (P t) + height T t (P t)

noncomputable def radius (ε τ : ℝ) : ℝ := ε * τ / (4 * (2 + ε))

end BoundedReconstruction
-- END SHARED DEFINITIONS
