module

public import Mathlib

@[expose] public section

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
def score (T : RootedTree V) (s x : V) : ℝ :=
  (T.dist s ⊥ + T.dist s x - T.dist ⊥ x) / 2

noncomputable def boundedOracle (T : RootedTree V) (τ : ℝ) (s t : V) : Option ℝ :=
  if T.dist s t ≤ τ then some (T.dist s t) else none

noncomputable def reassembledDistance (T : RootedTree V) (P : V → V)
    (inside : V → V → ℝ) (s t : V) : ℝ := by
  classical
  exact if P s = P t then inside s t
    else height T s (P s) + T.dist (P s) (P t) + height T t (P t)

def radius (ε τ : ℝ) : ℝ := ε * τ / (4 * (2 + ε))

end BoundedReconstruction
-- END SHARED DEFINITIONS

-- BEGIN SHARED LOWER DEFINITIONS
namespace BoundedReconstruction

namespace LowerBound

noncomputable section

inductive Quartet where
  | q01_23
  | q02_13
  | q03_12
  deriving DecidableEq

def quartetSide : Quartet → Fin 4 → Bool
  | .q01_23, b => decide (b.val < 2)
  | .q02_13, b => decide (b.val = 0 ∨ b.val = 2)
  | .q03_12, b => decide (b.val = 0 ∨ b.val = 3)

/-- Leaf addresses in four complete binary blobs. -/
abbrev BlobLeaf (h : ℕ) := Fin 4 × (Fin h → Bool)

/-- Unit-edge leaf distance inside a complete binary tree of height `h`. -/
def binaryLeafDistance : (h : ℕ) → (Fin h → Bool) → (Fin h → Bool) → ℕ
  | 0, _, _ => 0
  | h + 1, x, y =>
      if x 0 = y 0 then
        binaryLeafDistance h (fun i => x i.succ) (fun i => y i.succ)
      else 2 * (h + 1)

/-- Actual leaf path-distance formula of the specified quartet of blobs. -/
def quartetBlobDistance (h : ℕ) (q : Quartet) (x y : BlobLeaf h) : ℝ :=
  if x.1 = y.1 then (binaryLeafDistance h x.2 y.2 : ℝ)
  else 2 * (h : ℝ) + 2 + if quartetSide q x.1 = quartetSide q y.1 then 0 else 1

/-- The exact bounded oracle: equality at the cutoff remains observable. -/
def quartetOracle (h : ℕ) (q : Quartet) (τ : ℝ)
    (x y : BlobLeaf h) : Option ℝ := by
  classical
  exact if quartetBlobDistance h q x y ≤ τ
    then some (quartetBlobDistance h q x y) else none

def blobZero (h : ℕ) (b : Fin 4) : BlobLeaf h := (b, fun _ => false)

end

end LowerBound

end BoundedReconstruction
-- END SHARED LOWER DEFINITIONS

namespace BoundedReconstructionChallenge

open BoundedReconstruction

theorem induced_branch_depth {V : Type*} [SemilatticeInf V] [OrderBot V] [Fintype V]
    (T : RootedTree V) (L : Set V) (C : Finset V) {g r : ℝ}
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hd : DepthBound T L g)
    (hcover : Covers T L C r) {u b : V}
    (he : Edge u b) (hc : ∃ c ∈ C, b ≤ c) :
    ∃ c ∈ C, b ≤ c ∧ T.depth c - T.depth u ≤ g + 2 * r := by
  sorry

theorem exact_projection_minimum {V : Type*} [SemilatticeInf V] [OrderBot V] [Fintype V]
    (T : RootedTree V) (L : Set V) (C : Finset V) {g r τ : ℝ}
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hd : DepthBound T L g)
    (hcover : Covers T L C r) (hroot : (⊥ : V) ∈ C)
    (hτ : g + 3 * r ≤ τ) {s p : V}
    (hp : Projection C s p) (hs : T.depth s ≤ r) :
    (∃ x ∈ C, boundedOracle T τ s x = some (T.dist s x) ∧
      score T s x = height T s p) ∧
    (∀ x ∈ C, height T s p ≤ score T s x) := by
  sorry

theorem minimizer_location {V : Type*} [SemilatticeInf V] [OrderBot V]
    (T : RootedTree V) {C : Finset V} {s p x : V}
    (hp : Projection C s p) (hx : x ∈ C)
    (he : score T s x = height T s p) :
    p = s ⊓ x ∧ p ≤ x ∧ T.depth p = T.dist s ⊥ - height T s p := by
  sorry

theorem projection_fiber_bound {V : Type*} [SemilatticeInf V] [OrderBot V]
    (T : RootedTree V) {C : Finset V} {s t p : V} {r : ℝ}
    (hs : Projection C s p) (ht : Projection C t p)
    (hsr : height T s p ≤ r) (htr : height T t p ≤ r) :
    T.dist s t ≤ 2 * r := by
  sorry

theorem projection_fiber_gluing {V : Type*} [SemilatticeInf V] [OrderBot V]
    (T : RootedTree V) {C : Finset V} {s t p q : V}
    (hs : Projection C s p) (ht : Projection C t q) (hne : p ≠ q) :
    T.dist s t = height T s p + T.dist p q + height T t q := by
  sorry

theorem metric_reassembly {V : Type*} [SemilatticeInf V] [OrderBot V]
    (T : RootedTree V) (C : Finset V) (P : V → V) (inside : V → V → ℝ)
    (hp : ∀ s, Projection C s (P s))
    (hi : ∀ s t, P s = P t → inside s t = T.dist s t) :
    ∀ s t, reassembledDistance T P inside s t = T.dist s t := by
  sorry

theorem admissible_thresholds {ε τ g : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hg : 0 ≤ g) (hgap : (2 + ε) * g ≤ τ) :
    0 < radius ε τ ∧ radius ε τ < τ ∧
    2 * (g + 2 * radius ε τ) ≤ τ ∧
    g + 3 * radius ε τ ≤ τ ∧ 2 * radius ε τ ≤ τ := by
  sorry

theorem query_work_bound {n m W r L : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hmn : m ≤ n) (hcount : m ≤ 2 + 2 * W / r) :
    2 * n * m + m * m + 2 * n * L ≤
      6 * n + 6 * n * W / r + 2 * n * L := by
  sorry

theorem quartet_observation_equality (h : ℕ) (q q' : LowerBound.Quartet) (τ : ℝ)
    (hτ : τ < 2 * (h : ℝ) + 2) :
    LowerBound.quartetOracle h q τ = LowerBound.quartetOracle h q' τ := by
  sorry

theorem no_recovery_below_cutoff (h : ℕ) (τ : ℝ)
    (hτ : τ < 2 * (h : ℝ) + 2)
    (recover : (LowerBound.BlobLeaf h → LowerBound.BlobLeaf h → Option ℝ) →
      (LowerBound.BlobLeaf h → LowerBound.BlobLeaf h → ℝ)) :
    ¬ (recover (LowerBound.quartetOracle h .q01_23 τ) =
        LowerBound.quartetBlobDistance h .q01_23 ∧
      recover (LowerBound.quartetOracle h .q02_13 τ) =
        LowerBound.quartetBlobDistance h .q02_13) := by
  sorry

theorem sharp_leading_coefficient (c : ℝ) (hc : c < 2) :
    ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      LowerBound.quartetOracle h .q01_23 (c * ((h : ℝ) + 2)) =
        LowerBound.quartetOracle h .q02_13 (c * ((h : ℝ) + 2)) ∧
      LowerBound.quartetBlobDistance h .q01_23 ≠
        LowerBound.quartetBlobDistance h .q02_13 := by
  sorry

theorem quartet_leaf_number (h : ℕ) :
    Fintype.card (LowerBound.BlobLeaf h) = 4 * 2 ^ h := by
  sorry

end BoundedReconstructionChallenge
