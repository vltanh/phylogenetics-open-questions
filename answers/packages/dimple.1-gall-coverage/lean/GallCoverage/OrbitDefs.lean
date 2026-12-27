module

public import GallCoverage.SymmetryDefs

set_option autoImplicit false

@[expose] public section

namespace GallCoverageDraft

open Finset

/-- Orbits of vertices on one side of a binary incidence count. -/
structure Fan where
  size : ℕ
  pos : 0 < size
  paired : Bool

namespace Fan

def output (f : Fan) : List ℕ :=
  if f.paired then [2*f.size] else [f.size, f.size]

def units (f : Fan) := if f.size = 1 then 1 else 0

def sources (f : Fan) := if f.paired then f.units else 0

def bits (f : Fan) := if f.paired then f.size else 0

def links (f : Fan) := if f.paired then 0 else if 1 < f.size then 1 else 0

def spare (f : Fan) := if f.paired then 0 else f.size-2

end Fan

def load (l : List ℕ) := (l.map (fun n => n-2)).sum

def mass (l : List Fan) (f : Fan → ℕ) := (l.map f).sum

/-- The incoming and outgoing lists also include a slot of size one at
the root and a slot of size one for each labelled terminal reticulation. -/
def balanced (splits joins : List Fan) (tips : ℕ) : Prop :=
  List.Perm
    (1 :: ((splits.flatMap Fan.output) ++ (joins.map Fan.size)))
    (List.replicate tips 1 ++ splits.map Fan.size ++ joins.flatMap Fan.output)

/-- A first encounter is either the fixed reticulation at an exit or
a particular incoming slot of a moving orbit with two input orbits. -/
abbrev Encounter (m exits : ℕ) := Fin exits ⊕ (Fin m × Bool)

def channels (sources m exits : ℕ) : Prop :=
  ∃ reach : Fin sources → Encounter m exits → Prop,
    (∀ i j e, reach i e → reach j e → i = j) ∧
    ∀ i, (¬ ∃ e, reach i e) → sources = 1 ∧ m = 0 ∧ exits = 0

structure OrbitData {G V : Type*} (D : BinaryAction G V) (k a : ℕ) where
  splits : List Fan
  joins : List Fan
  tips : ℕ
  parallelPairs : ℕ
  anchors : a = tips + parallelPairs
  charge : mass joins Fan.size = k
  fixed : a ≤ mass joins Fan.units
  orientations : D.folds.card = mass splits Fan.bits
  incidence : balanced splits joins tips
  paths : channels (mass splits Fan.sources) (mass joins Fan.links) (mass joins Fan.units - a)
  /-- Predecessor of the first moving reticulation in a component entered at the root. -/
  predecessor : mass splits Fan.sources = 1 → mass joins Fan.links = 0 →
    mass joins Fan.units = a → a < k →
    forced D ∨ ∃ f ∈ splits, f.paired = false ∧ 2 < f.size

end GallCoverageDraft
