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

namespace TreeSwapChallenge
open TreeSwap Finset

theorem nearest_pair_exists {V : Type*} [DecidableEq V]
    (d : V → V → ℝ) (S : Finset V) (x : V) (hcard : 2 ≤ S.card) :
    ∃ a b, NearestPair d S x a b := by
  sorry

theorem nearest_pair_cost {V : Type*} [DecidableEq V]
    {d : V → V → ℝ} {S : Finset V} {x a b : V}
    (pair : NearestPair d S x a b) : nearest d S x = d x a := by
  sorry

theorem nearest_after_swap {V : Type*} [DecidableEq V]
    {d : V → V → ℝ} {S : Finset V} {x a b : V}
    (pair : NearestPair d S x a b) (m f : V) :
    nearest d (exchange S m f) x =
      min (if a = m then d x b else d x a) (d x f) := by
  sorry

theorem singleton_change {V : Type*} [DecidableEq V]
    (d : V → V → ℝ) (U : Finset V) (w : V → ℝ) (m f : V) :
    cost d U w (exchange {m} m f) - cost d U w {m} =
      ∑ x ∈ U, w x * (d x f - d x m) := by
  sorry

theorem min_hinge (a t : ℝ) : min a t = a - hinge a t := by
  sorry

theorem swap_delta_formula {V : Type*} [DecidableEq V]
    (d : V → V → ℝ) (U S : Finset V) (w : V → ℝ) (a b : V → V)
    (pairs : ∀ x ∈ U, NearestPair d S x (a x) (b x)) (m f : V) :
    cost d U w (exchange S m f) - cost d U w S =
      formulaScore d U w (fun x => d x (a x)) (fun x => d x (b x)) a m f := by
  sorry

theorem split_distance_routes {V E : Type*} [DecidableEq E]
    (edges : Finset E) (length : E → ℝ) (side : E → V → Bool)
    (x c y : V) (between : CutBetween side x c y) :
    splitDistance edges length side x y =
      splitDistance edges length side x c + splitDistance edges length side c y := by
  sorry

theorem separator_cones {V E C : Type*} [DecidableEq V] [DecidableEq E]
    [DecidableEq C] (edges : Finset E) (length : E → ℝ)
    (side : E → V → Bool) (cert : SeparatorCertificate V E C side)
    (U : Finset V) (w r : V → ℝ) (y : V) :
    separatorCones cert (splitDistance edges length side) U w r y =
      coneSum (splitDistance edges length side) U w r y := by
  sorry

theorem threshold_moments {I : Type*} [DecidableEq I]
    (A : Finset I) (w t : I → ℝ) (q : ℝ) :
    (∑ i ∈ A, w i * hinge (t i) q) =
      (∑ i ∈ A.filter (fun i => q < t i), w i * t i) -
        q * (∑ i ∈ A.filter (fun i => q < t i), w i) := by
  sorry

theorem certified_swap_scores {V E C : Type*} [DecidableEq V] [DecidableEq E]
    [DecidableEq C] (edges : Finset E) (length : E → ℝ)
    (side : E → V → Bool) (cert : SeparatorCertificate V E C side)
    (U S : Finset V) (w : V → ℝ) (a b : V → V)
    (pairs : ∀ x ∈ U, NearestPair (splitDistance edges length side) S x (a x) (b x))
    (m f : V) :
    cost (splitDistance edges length side) U w (exchange S m f) -
        cost (splitDistance edges length side) U w S =
      certificateScore cert (splitDistance edges length side) U w
        (fun x => splitDistance edges length side x (a x))
        (fun x => splitDistance edges length side x (b x)) a m f := by
  sorry

theorem incidence_budget {V C : Type*} [DecidableEq V]
    (U : Finset V) (ancestors : V → Finset C) (h : ℕ)
    (bounded : ∀ x ∈ U, (ancestors x).card ≤ h) :
    incidenceCount U ancestors ≤ U.card * h := by
  sorry

end TreeSwapChallenge
