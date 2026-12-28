import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace PAMTraps

open scoped BigOperators

abbrev Leaf (k : ℕ) := Unit ⊕ (Fin (k - 1) ⊕ Fin k)

/-- Every leaf subset is a choice of the anchor and subsets of the two disjoint labelled classes. -/
structure Selection (k : ℕ) where
  anchor : Bool
  longs : Finset (Fin (k - 1))
  mediums : Finset (Fin k)
  deriving DecidableEq

def anchorSet {k : ℕ} (s : Selection k) : Finset Unit :=
  if s.anchor then {()} else ∅

def leaves {k : ℕ} (s : Selection k) : Finset (Leaf k) :=
  (anchorSet s).disjSum (s.longs.disjSum s.mediums)

def size {k : ℕ} (s : Selection k) : ℕ :=
  (if s.anchor then 1 else 0) + s.longs.card + s.mediums.card

def Feasible {k : ℕ} (s : Selection k) : Prop := size s = k

def Selected {k : ℕ} (s : Selection k) : Leaf k → Prop
  | .inl _ => s.anchor = true
  | .inr (.inl i) => i ∈ s.longs
  | .inr (.inr i) => i ∈ s.mediums

instance {k : ℕ} (s : Selection k) (x : Leaf k) : Decidable (Selected s x) := by
  cases x with
  | inl u => exact inferInstanceAs (Decidable (s.anchor = true))
  | inr x =>
    cases x with
    | inl i => exact inferInstanceAs (Decidable (i ∈ s.longs))
    | inr i => exact inferInstanceAs (Decidable (i ∈ s.mediums))

def radius (k : ℕ) : Leaf k → ℝ
  | .inl _ => 1
  | .inr (.inl _) => 6 * k + 1
  | .inr (.inr _) => 2

def mass (k : ℕ) : Leaf k → ℝ
  | .inl _ => 5 * k * (2 * k + 1)
  | .inr (.inl _) => 6 * k + 1
  | .inr (.inr _) => 6 * k * (2 * k + 1)

/-- The path distance between leaves of the star with the given pendant lengths. -/
def dist (k : ℕ) (x y : Leaf k) : ℝ :=
  if x = y then 0 else radius k x + radius k y

def minRadius {k : ℕ} (s : Selection k) : ℝ := if s.anchor then 1 else 2

/-- Certified as the actual minimum path distance in Metric.lean for feasible selections. -/
def nearest {k : ℕ} (s : Selection k) (x : Leaf k) : ℝ :=
  if Selected s x then 0 else radius k x + minRadius s

def cost {k : ℕ} (s : Selection k) : ℝ :=
  ∑ x : Leaf k, mass k x * nearest s x

def bad (k : ℕ) : Selection k := ⟨true, Finset.univ, ∅⟩
def good (k : ℕ) : Selection k := ⟨false, ∅, Finset.univ⟩

/-- Number of newly opened facilities; between equal-size selections this is the swap radius. -/
def exchanges {k : ℕ} (s t : Selection k) : ℕ := (leaves t \ leaves s).card

def baseline (k : ℕ) : ℝ := 18 * (k : ℝ)^2 * (2 * k + 1)
def gap (k : ℕ) : ℝ := 6 * k + 3
def slope (k : ℕ) : ℝ := 12 * (k : ℝ)^2 - 3

end PAMTraps
-- END SHARED DEFINITIONS

namespace PAMTrapsChallenge

open PAMTraps

theorem card_leaves {k : ℕ} (s : Selection k) : (leaves s).card = size s := by
  sorry

theorem dist_nonneg {k : ℕ} (x y : Leaf k) : 0 ≤ dist k x y := by
  sorry

theorem dist_eq_zero_iff {k : ℕ} (x y : Leaf k) : dist k x y = 0 ↔ x = y := by
  sorry

theorem dist_symm {k : ℕ} (x y : Leaf k) : dist k x y = dist k y x := by
  sorry

theorem dist_triangle {k : ℕ} (x y z : Leaf k) :
    dist k x z ≤ dist k x y + dist k y z := by
  sorry

theorem nearest_isLeast {k : ℕ} (s : Selection k) (hk : 1 ≤ k)
    (hf : Feasible s) (x : Leaf k) :
    IsLeast {r : ℝ | ∃ y, Selected s y ∧ dist k x y = r} (nearest s x) := by
  sorry

theorem exchanges_bad {k : ℕ} (s : Selection k) : exchanges (bad k) s = s.mediums.card := by
  sorry

theorem cost_profile {k : ℕ} (s : Selection k) (hk : 1 ≤ k) (hf : Feasible s) :
    cost s = if s.anchor then baseline k + 2 * s.mediums.card
      else baseline k + ((k : ℝ) - s.mediums.card) * slope k - gap k := by
  sorry

theorem bad_cost (k : ℕ) (hk : 1 ≤ k) : cost (bad k) = baseline k := by
  sorry

theorem good_cost (k : ℕ) (hk : 1 ≤ k) : cost (good k) = baseline k - gap k := by
  sorry

theorem all_proper_exchanges_worse {k : ℕ} (s : Selection k) (hk : 2 ≤ k)
    (hf : Feasible s) (hpos : 0 < exchanges (bad k) s)
    (hlt : exchanges (bad k) s < k) : cost (bad k) + 2 ≤ cost s := by
  sorry

theorem good_unique {k : ℕ} (s : Selection k) (hk : 2 ≤ k) (hf : Feasible s)
    (hne : s ≠ good k) : cost (good k) < cost s := by
  sorry

theorem escape_iff_good {k : ℕ} (s : Selection k) (hk : 2 ≤ k) (hf : Feasible s) :
    cost s < cost (bad k) ↔ s = good k := by
  sorry

theorem improving_exchange_radius {k : ℕ} (s : Selection k) (hk : 2 ≤ k)
    (hf : Feasible s) (hi : cost s < cost (bad k)) : exchanges (bad k) s = k := by
  sorry

theorem perturbed_gap {α : Type*} (f g : α → ℝ) (x y : α) (δ : ℝ)
    (hxy : f x + 2 ≤ f y) (hδ : δ < 1)
    (hx : |g x - f x| ≤ δ) (hy : |g y - f y| ≤ δ) : g x < g y := by
  sorry

end PAMTrapsChallenge
