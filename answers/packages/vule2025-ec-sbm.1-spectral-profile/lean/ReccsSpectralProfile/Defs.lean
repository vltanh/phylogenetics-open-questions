module

public import Mathlib

@[expose] public section

namespace ReccsSpectralProfile

open scoped BigOperators

abbrev Adjacency (V : Type*) := V → V → Bool

def simple {V : Type*} (graph : Adjacency V) : Prop :=
  (∀ v, graph v v = false) ∧ (∀ u v, graph u v = graph v u)

def degree {V : Type*} [Fintype V] (graph : Adjacency V) (vertex : V) : Nat :=
  (Finset.univ.filter (fun w => graph vertex w = true)).card

def internalDegree {V : Type*} [Fintype V]
    (graph : Adjacency V) (block : V → Bool) (v : V) (child : Bool) : Nat :=
  (Finset.univ.filter (fun w => block w = child ∧ graph v w = true)).card

/-- Ordered block-edge counts, hence the same-block entry is doubled. -/
def blockCount {V : Type*} [Fintype V]
    (graph : Adjacency V) (block : V → Bool) (a b : Bool) : Nat :=
  ∑ u, if block u = a then internalDegree graph block u b else 0

def cutSize {V : Type*} [Fintype V] [DecidableEq V]
    (graph : Adjacency V) (side block : Finset V) : Nat :=
  ∑ u ∈ side, ((block \ side).filter (fun w => graph u w = true)).card

def cutMinimum {V : Type*} [Fintype V] [DecidableEq V]
    (graph : Adjacency V) (block : Finset V) (k : Nat) : Prop :=
  (∀ side : Finset V, side.Nonempty → side ⊂ block → k ≤ cutSize graph side block) ∧
    ∃ side : Finset V, side.Nonempty ∧ side ⊂ block ∧ cutSize graph side block = k

def blockVertices {V : Type*} [Fintype V] (block : V → Bool) (b : Bool) : Finset V :=
  Finset.univ.filter (fun v => block v = b)

def profileMatches {V : Type*} [Fintype V] [DecidableEq V]
    (first second : Adjacency V) (block : V → Bool) : Prop :=
  (∀ v, degree first v = degree second v) ∧
    (∀ a b, blockCount first block a b = blockCount second block a b) ∧
    (∀ b k, cutMinimum first (blockVertices block b) k ↔
              cutMinimum second (blockVertices block b) k)

def blockDegreesMatch {V : Type*} [Fintype V]
    (first second : Adjacency V) (block : V → Bool) : Prop :=
  ∀ v b, internalDegree first block v b = internalDegree second block v b

def matchingAcrossBlocks {V : Type*} (first second : Adjacency (V × Bool)) : Prop :=
  ∀ u v a b, a ≠ b → first (u, a) (v, b) = second (u, a) (v, b)

def connected {V : Type*} [Fintype V] [DecidableEq V] (graph : Adjacency V) : Prop :=
  ∀ side : Finset V, side.Nonempty → side ⊂ Finset.univ → 0 < cutSize graph side Finset.univ

def triangleFree {V : Type*} (graph : Adjacency V) : Prop :=
  ∀ a b c, graph a b = true → graph b c = true → graph c a = false

def bipartite {V : Type*} (graph : Adjacency V) : Prop :=
  ∃ color : V → Bool, ∀ u v, graph u v = true → color u ≠ color v

def cycleAdjacent (size a b : Nat) : Bool :=
  (a != b) && (((a + 1) % size == b) || ((b + 1) % size == a))

def torusLayers (blockSize width height : Nat) : Adjacency (Fin blockSize × Bool) :=
  fun u v =>
    let ux := u.1.val % width
    let vx := v.1.val % width
    let uy := u.1.val / width
    let vy := v.1.val / width
    ((u.2 != v.2) && (u.1 == v.1)) ||
      ((u.2 == v.2) &&
        (((uy == vy) && cycleAdjacent width ux vx) ||
         ((ux == vx) && cycleAdjacent height uy vy)))

def slowTorus (m : Nat) : Adjacency (Fin (5 * m * m) × Bool) :=
  torusLayers (5 * m * m) (m * m) 5

def fasterTorus (m : Nat) : Adjacency (Fin (5 * m * m) × Bool) :=
  torusLayers (5 * m * m) m (5 * m)

noncomputable def energy {V : Type*} [Fintype V]
    (graph : Adjacency V) (f : V → ℝ) : ℝ :=
  (∑ u, ∑ v, if graph u v then (f u - f v) ^ 2 else 0) / 2

noncomputable def centeredUnit {V : Type*} [Fintype V]
    (weight : V → ℝ) : Set (V → ℝ) :=
  {f | (∑ v, weight v * f v) = 0 ∧ (∑ v, weight v * f v ^ 2) = 1}

noncomputable def gap {V : Type*} [Fintype V] (graph : Adjacency V) : ℝ :=
  sInf ((energy graph) '' (centeredUnit (fun v => (degree graph v : ℝ))))

noncomputable def characteristicTime (spectralGap : ℝ) : ℝ :=
  1 / (-Real.log (1 - spectralGap))

noncomputable def cycleGap (n : Nat) : ℝ :=
  2 - 2 * Real.cos (2 * Real.pi / (n : ℝ))

end ReccsSpectralProfile
