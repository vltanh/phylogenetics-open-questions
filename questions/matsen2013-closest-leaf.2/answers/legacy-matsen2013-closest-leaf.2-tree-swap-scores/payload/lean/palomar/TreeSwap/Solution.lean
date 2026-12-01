module

public import TreeSwap.Separator

@[expose] public section

namespace TreeSwapChallenge
open TreeSwap Finset

theorem nearest_pair_exists {V : Type*} [DecidableEq V]
    (d : V → V → ℝ) (S : Finset V) (x : V) (hcard : 2 ≤ S.card) :
    ∃ a b, NearestPair d S x a b := by
  exact TreeSwap.nearest_pair_exists d S x hcard

theorem nearest_pair_cost {V : Type*} [DecidableEq V]
    {d : V → V → ℝ} {S : Finset V} {x a b : V}
    (pair : NearestPair d S x a b) : nearest d S x = d x a := by
  exact TreeSwap.nearest_pair_cost pair

theorem nearest_after_swap {V : Type*} [DecidableEq V]
    {d : V → V → ℝ} {S : Finset V} {x a b : V}
    (pair : NearestPair d S x a b) (m f : V) :
    nearest d (exchange S m f) x =
      min (if a = m then d x b else d x a) (d x f) := by
  exact TreeSwap.nearest_after_swap pair m f

theorem singleton_change {V : Type*} [DecidableEq V]
    (d : V → V → ℝ) (U : Finset V) (w : V → ℝ) (m f : V) :
    cost d U w (exchange {m} m f) - cost d U w {m} =
      ∑ x ∈ U, w x * (d x f - d x m) := by
  exact TreeSwap.singleton_change d U w m f

theorem min_hinge (a t : ℝ) : min a t = a - hinge a t := by
  exact TreeSwap.min_hinge a t

theorem swap_delta_formula {V : Type*} [DecidableEq V]
    (d : V → V → ℝ) (U S : Finset V) (w : V → ℝ) (a b : V → V)
    (pairs : ∀ x ∈ U, NearestPair d S x (a x) (b x)) (m f : V) :
    cost d U w (exchange S m f) - cost d U w S =
      formulaScore d U w (fun x => d x (a x)) (fun x => d x (b x)) a m f := by
  exact TreeSwap.swap_delta_formula d U S w a b pairs m f

theorem split_distance_routes {V E : Type*} [DecidableEq E]
    (edges : Finset E) (length : E → ℝ) (side : E → V → Bool)
    (x c y : V) (between : CutBetween side x c y) :
    splitDistance edges length side x y =
      splitDistance edges length side x c + splitDistance edges length side c y := by
  exact TreeSwap.split_distance_routes edges length side x c y between

theorem separator_cones {V E C : Type*} [DecidableEq V] [DecidableEq E]
    [DecidableEq C] (edges : Finset E) (length : E → ℝ)
    (side : E → V → Bool) (cert : SeparatorCertificate V E C side)
    (U : Finset V) (w r : V → ℝ) (y : V) :
    separatorCones cert (splitDistance edges length side) U w r y =
      coneSum (splitDistance edges length side) U w r y := by
  exact TreeSwap.separator_cones edges length side cert U w r y

theorem threshold_moments {I : Type*} [DecidableEq I]
    (A : Finset I) (w t : I → ℝ) (q : ℝ) :
    (∑ i ∈ A, w i * hinge (t i) q) =
      (∑ i ∈ A.filter (fun i => q < t i), w i * t i) -
        q * (∑ i ∈ A.filter (fun i => q < t i), w i) := by
  exact TreeSwap.threshold_moments A w t q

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
  exact TreeSwap.certified_swap_scores edges length side cert U S w a b pairs m f

theorem incidence_budget {V C : Type*} [DecidableEq V]
    (U : Finset V) (ancestors : V → Finset C) (h : ℕ)
    (bounded : ∀ x ∈ U, (ancestors x).card ≤ h) :
    incidenceCount U ancestors ≤ U.card * h := by
  exact TreeSwap.incidence_budget U ancestors h bounded

end TreeSwapChallenge
