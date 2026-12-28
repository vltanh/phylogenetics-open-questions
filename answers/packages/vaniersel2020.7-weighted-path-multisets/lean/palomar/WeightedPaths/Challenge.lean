module

public import WeightedPaths.Defs

@[expose] public noncomputable section

set_option autoImplicit false

namespace WeightedPaths

open scoped Classical BigOperators

theorem twiceInverse_readings (w : WeightVector) :
    twiceInverse (readings w) = w.map (fun v => 2*v) := by
  sorry

theorem readings_residual (w : WeightVector) :
    residual (readings w).2.1 (readings w).2.2 := by
  sorry

theorem exact_theta_fibre {w : WeightVector} (h : edgeWeightNonnegative w)
    (hd : rowMultisets (readings w) = rowMultisets (castRows exampleRows)) :
    w = firstInts.map Int.cast ∨ w = secondInts.map Int.cast := by
  sorry

theorem exact_unique_theta_fibre {w : WeightVector} (h : edgeWeightNonnegative w)
    (hd : rowMultisets (readings w) = rowMultisets (castRows uniqueRows)) :
    w = uniqueInts.map Int.cast := by
  sorry

theorem theta_fibre_total {w : WeightVector} (h : edgeWeightNonnegative w)
    (hd : rowMultisets (readings w) = rowMultisets (castRows exampleRows)) :
    totalWeight w = 39 := by
  sorry

theorem theta_witness_rows :
    rowMultisets (readings (firstInts.map Int.cast)) = rowMultisets (castRows exampleRows) ∧
    rowMultisets (readings (secondInts.map Int.cast)) = rowMultisets (castRows exampleRows) ∧
    rowMultisets (readings (uniqueInts.map Int.cast)) = rowMultisets (castRows uniqueRows) := by
  sorry

theorem theta_network (w : WeightVector) :
    binary (theta w).graph ∧ bounded (theta w).graph 2 := by
  sorry

theorem witness_costs : cost first = 39 ∧ cost second = 39 := by
  sorry

theorem witness_positive : positive first ∧ positive second := by
  sorry

theorem witness_distinct : ¬ weightedIso first second := by
  sorry

theorem face_support {m : ℕ} (S : Finset (Fin m → ℝ)) (hn : S.Nonempty)
    (hv : ∀ v ∈ S, ∀ i, 0 ≤ v i) :
    (∀ i, ∃ v ∈ S, 0 < v i) ↔
    ∃ w : (Fin m → ℝ) → ℝ, (∀ v ∈ S, 0 ≤ w v) ∧
      (∑ v ∈ S, w v) = 1 ∧ ∀ i, 0 < ∑ v ∈ S, w v*v i := by
  sorry

theorem two_order_cost (u v t : ℝ) (xz yz : List ℝ) :
    totalWeight (twiceInverse ([u,v,t],xz,yz)) =
      totalWeight (twiceInverse ([v,u,t],xz,yz)) := by
  sorry

theorem diamond_shrink (w : DiamondWeights) (hw : diamondPositive w)
    (e : ℝ) (he : 0 < e) (ha : e < w.a) (hb : e < w.b) (hc : e < w.c) (hd : e < w.d) :
    ∃ z, diamondPositive z ∧ diamondReadings z = diamondReadings w ∧
      diamondCost z = diamondCost w - 2*e := by
  sorry

theorem diamond_strict_lower (w : DiamondWeights) (hw : diamondPositive w)
    {x : ℝ} (hx : x ∈ diamondReadings w) : x < diamondCost w := by
  sorry

theorem diamond_approaches (L delta e : ℝ) (hL : 0 < L) (hd : 0 < delta) (he : 0 < e) :
    ∃ z, diamondPositive z ∧ diamondReadings z = [L,L,L+delta,L+delta] ∧
      diamondCost z < L+delta+e := by
  sorry

theorem theta_paths_present (v : WeightVector) :
    (∀ w ∈ xyRoutes, w ∈ routes (theta v).graph 0 1) ∧
    (∀ w ∈ xzRoutes, w ∈ routes (theta v).graph 0 2) ∧
    (∀ w ∈ yzRoutes, w ∈ routes (theta v).graph 1 2) := by
  sorry

theorem theta_route_lengths (v : WeightVector) :
    (xyRoutes.map (lengthOf (theta v)), xzRoutes.map (lengthOf (theta v)),
      yzRoutes.map (lengthOf (theta v))) = readings v := by
  sorry

end WeightedPaths
