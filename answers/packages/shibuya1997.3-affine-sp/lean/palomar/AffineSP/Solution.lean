module

public import AffineSP.Core

public section

open scoped BigOperators
open AffineSP

namespace AffineSPChallenge

theorem append_shape_eq {d : ℕ} (masks : List (Col d)) (mask : Col d) :
    shape (masks ++ [mask]) = appendShape (shape masks) mask := by
  exact AffineSP.append_shape_eq masks mask

theorem projection_equals_lift {d : ℕ} {α : Type} (s : Fin d → List α)
    (w : Fin d → Fin d → ℚ) (c : Costs α) (t : ℚ) (masks : List (Col d)) (h : legal s masks) :
    score s w c t masks = liftedScore s w c t (fun _ => 0) (fun _ => 0) masks := by
  exact AffineSP.projection_equals_lift s w c t masks h

theorem lifted_score_affine {d : ℕ} {α : Type} (s : Fin d → List α)
    (w : Fin d → Fin d → ℚ) (c : Costs α) (hc : c.affine) (masks : List (Col d)) :
    ∃ a b : ℚ, ∀ t, liftedScore s w c t (fun _ => 0) (fun _ => 0) masks = a + b * t := by
  exact AffineSP.lifted_score_affine s w c hc masks

theorem threshold_prefix {V : Type} (edges : Set (Arc V)) (finish start : V) (D : V → ℚ)
    (hD : suffixMin edges finish D) (spent ceiling : ℚ) :
    (∃ path : List (Arc V), follows start finish path ∧
      (∀ edge ∈ path, edge ∈ edges) ∧ spent + pathCost path ≤ ceiling) ↔
      spent + D start ≤ ceiling := by
  exact AffineSP.threshold_prefix edges finish start D hD spent ceiling

theorem optimal_iff_tight {V : Type} (edges : Set (Arc V)) (finish start : V) (D : V → ℚ)
    (hD : suffixMin edges finish D) (endZero : D finish = 0) (path : List (Arc V))
    (hp : follows start finish path) (he : ∀ e ∈ path, e ∈ edges) :
    pathCost path = D start ↔
      ∀ edge ∈ path, edge.cost + D edge.head = D edge.tail := by
  exact AffineSP.optimal_iff_tight edges finish start D hD endZero path hp he

theorem constant_open_cell {I : Type} (a b : I → ℚ) (u v : ℚ) (base : I)
    (hu : optimalAt a b u base) (hv : optimalAt a b v base)
    (x y : ℚ) (hx : u < x ∧ x < v) (hy : u < y ∧ y < v) :
    ∀ i, optimalAt a b x i ↔ optimalAt a b y i := by
  exact AffineSP.constant_open_cell a b u v base hu hv x y hx hy

theorem breakpoint_partition {I : Type} [Fintype I] (a b : I → ℚ) (lo hi : ℚ)
    (_h : lo ≤ hi) :
    ∃ points : Finset ℚ,
      (∀ t : ℚ, t ∈ points ↔
        lo < t ∧ t < hi ∧ ∃ i j, optimalAt a b t i ∧ optimalAt a b t j ∧ b i ≠ b j) ∧
      ∀ x y : ℚ, lo < x → x ≤ y → y < hi →
        (∀ p ∈ points, p < x ∨ y < p) →
        ∀ i, optimalAt a b x i ↔ optimalAt a b y i := by
  exact AffineSP.breakpoint_partition a b lo hi _h

theorem two_excursions_interact :
    departures reference reference = 0 ∧ departures reference firstEdit = 1 ∧
    departures reference secondEdit = 1 ∧ departures reference bothEdits = 2 ∧
    fixtureCost reference = 12 ∧ fixtureCost firstEdit = 16 ∧
    fixtureCost secondEdit = 16 ∧ fixtureCost bothEdits = 19 := by
  exact AffineSP.two_excursions_interact

theorem anchored_excursion_costs :
    departures anchoredReference anchoredFirst = 1 ∧
    departures anchoredReference anchoredSecond = 1 ∧
    departures anchoredReference anchoredBoth = 2 ∧
    anchoredCost anchoredReference = 11 ∧ anchoredCost anchoredFirst = 19 ∧
    anchoredCost anchoredSecond = 19 ∧ anchoredCost anchoredBoth = 26 := by
  exact AffineSP.anchored_excursion_costs

end AffineSPChallenge
