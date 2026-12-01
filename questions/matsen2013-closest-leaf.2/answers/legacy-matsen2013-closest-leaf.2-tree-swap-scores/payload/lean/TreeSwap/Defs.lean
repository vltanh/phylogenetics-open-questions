module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace TreeSwap

open Finset

noncomputable def nearest {V : Type*} [DecidableEq V]
    (d : V → V → ℝ) (S : Finset V) (x : V) : ℝ :=
  if h : (S.image (d x)).Nonempty then (S.image (d x)).min' h else 0

def exchange {V : Type*} [DecidableEq V] (S : Finset V) (m f : V) : Finset V :=
  insert f (S.erase m)

noncomputable def cost {V : Type*} [DecidableEq V]
    (d : V → V → ℝ) (U : Finset V) (w : V → ℝ) (S : Finset V) : ℝ :=
  ∑ x ∈ U, w x * nearest d S x

def hinge (r t : ℝ) : ℝ := max 0 (r - t)

structure NearestPair {V : Type*} [DecidableEq V]
    (d : V → V → ℝ) (S : Finset V) (x a b : V) : Prop where
  first_mem : a ∈ S
  second_mem : b ∈ S
  distinct : b ≠ a
  first_le : ∀ v ∈ S, d x a ≤ d x v
  second_le : ∀ v ∈ S, v ≠ a → d x b ≤ d x v

noncomputable def coneSum {V : Type*} [DecidableEq V]
    (d : V → V → ℝ) (U : Finset V) (w r : V → ℝ) (f : V) : ℝ :=
  ∑ x ∈ U, w x * hinge (r x) (d x f)

def ownedWeight {V : Type*} [DecidableEq V]
    (w : V → ℝ) (owner : V → V) (m : V) (x : V) : ℝ :=
  if owner x = m then w x else 0

noncomputable def removal {V : Type*} [DecidableEq V]
    (U : Finset V) (w r₁ r₂ : V → ℝ) (owner : V → V) (m : V) : ℝ :=
  ∑ x ∈ U, ownedWeight w owner m x * (r₂ x - r₁ x)

noncomputable def formulaScore {V : Type*} [DecidableEq V]
    (d : V → V → ℝ) (U : Finset V) (w r₁ r₂ : V → ℝ)
    (owner : V → V) (m f : V) : ℝ :=
  -coneSum d U w r₁ f + removal U w r₁ r₂ owner m
    - coneSum d U (ownedWeight w owner m) r₂ f
    + coneSum d U (ownedWeight w owner m) r₁ f

/-- Weighted cut distance. On a tree, the cuts are its edge bipartitions. -/
noncomputable def splitDistance {V E : Type*} [DecidableEq E]
    (edges : Finset E) (length : E → ℝ) (side : E → V → Bool) (x y : V) : ℝ :=
  ∑ e ∈ edges, length e * (if side e x = side e y then 0 else 1)

/-- Every edge cut placing x and y together also places c with them. -/
def CutBetween {V E : Type*} (side : E → V → Bool) (x c y : V) : Prop :=
  ∀ e, side e x = side e y → side e c = side e x

/-- A checkable separator interface, with no score or kernel equality assumed.
`whole c` is its current component; `blocked c y` is the child containing y.
The finite-tree/centroid construction of this interface is outside this draft. -/
structure SeparatorCertificate (V E C : Type*) [DecidableEq V] [DecidableEq C]
    (side : E → V → Bool) where
  hub : C → V
  ancestors : V → Finset C
  whole : C → Finset V
  blocked : C → V → Finset V
  blocked_subset : ∀ c y, blocked c y ⊆ whole c
  unique_route : ∀ x y, ∃! c, c ∈ ancestors y ∧ x ∈ whole c ∧ x ∉ blocked c y
  between : ∀ x y c, c ∈ ancestors y → x ∈ whole c → x ∉ blocked c y →
    CutBetween side x (hub c) y

noncomputable def separatorCones {V E C : Type*} [DecidableEq V] [DecidableEq C]
    {side : E → V → Bool} (cert : SeparatorCertificate V E C side)
    (d : V → V → ℝ) (U : Finset V) (w r : V → ℝ) (y : V) : ℝ :=
  ∑ c ∈ cert.ancestors y,
    ((∑ x ∈ U, if x ∈ cert.whole c then
        w x * hinge (r x - d x (cert.hub c)) (d (cert.hub c) y) else 0) -
     (∑ x ∈ U, if x ∈ cert.blocked c y then
        w x * hinge (r x - d x (cert.hub c)) (d (cert.hub c) y) else 0))

noncomputable def certificateScore {V E C : Type*} [DecidableEq V] [DecidableEq C]
    {side : E → V → Bool} (cert : SeparatorCertificate V E C side)
    (d : V → V → ℝ) (U : Finset V) (w r₁ r₂ : V → ℝ)
    (owner : V → V) (m f : V) : ℝ :=
  -separatorCones cert d U w r₁ f + removal U w r₁ r₂ owner m
    - separatorCones cert d U (ownedWeight w owner m) r₂ f
    + separatorCones cert d U (ownedWeight w owner m) r₁ f

def incidenceCount {V C : Type*} [DecidableEq V]
    (U : Finset V) (ancestors : V → Finset C) : ℕ :=
  ∑ x ∈ U, (ancestors x).card

end TreeSwap
-- END SHARED DEFINITIONS
