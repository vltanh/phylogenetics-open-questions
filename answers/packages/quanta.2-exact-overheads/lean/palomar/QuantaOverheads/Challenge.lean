import QuantaOverheads.Model

namespace QuantaOverheadsDraft

theorem distinct_pair_exclusion {U : Type*} [Fintype U] [DecidableEq U]
    (m : U → ℚ) (u v : U) (h : u ≠ v) :
    pairMass (excluding m u v) =
      pairMass m - coMass m u - coMass m v + m u * m v := by
  sorry

theorem sum_projection_additive {I O : Type*} [Fintype I] [DecidableEq O]
    (collapse : I → Option O) (x y : I → ℚ) (target : O) :
    projectSum collapse (fun i => x i + y i) target =
      projectSum collapse x target + projectSum collapse y target := by
  sorry

theorem uniform_support_mean {I O : Type*} [Fintype I] [DecidableEq O]
    (collapse : I → Option O) (weights : I → ℚ) (target : O)
    (positive : ∀ i, 0 ≤ weights i) (count : ℕ) (hc : 0 < count)
    (hSupport : supportCount collapse weights target = count) :
    projectMean collapse weights target =
      projectSum collapse (fun i => weights i / (count : ℚ)) target := by
  sorry

theorem native_mean_nonadditive :
    projectMean pairCollapse (![1, 1] : Fin 2 → ℚ) () = 1 ∧
    projectMean pairCollapse (![1, 0] : Fin 2 → ℚ) () = 1 ∧
    projectMean pairCollapse (![2, 1] : Fin 2 → ℚ) () = 3 / 2 := by
  sorry

theorem product_minimizers {I : Type*} [Fintype I] {X : I → Type*}
    (valid : ∀ i, X i → Prop) (scale : I → ℚ) (hs : ∀ i, 0 < scale i)
    (score : ∀ i, X i → ℚ) (choice : ∀ i, X i) :
    (feasibleProduct valid choice ∧
      ∀ other, feasibleProduct valid other →
        summedEnergy scale score choice ≤ summedEnergy scale score other) ↔
    (∀ i, valid i (choice i) ∧ ∀ other, valid i other → score i (choice i) ≤ score i other) := by
  sorry

theorem single_break_separates {I : Type*} [Fintype I]
    (coefficient broken steady : I → ℚ) (penalty : ℚ)
    (hb : ∀ i, 0 ≤ broken i ∧ broken i ≤ 1) (hs : ∀ i, 0 ≤ steady i ∧ steady i ≤ 1)
    (hp : (∑ i, |coefficient i|) < penalty) :
    expandedEnergy coefficient steady < expandedEnergy coefficient broken + penalty := by
  sorry

theorem next_fit_bound (capacity : ℕ) (loads : List ℕ) (hc : 0 < capacity)
    (valid_loads : ∀ load ∈ loads, 0 < load ∧ load ≤ capacity)
    (hAdjacent : ∀ i : ℕ, ∀ h : i + 1 < loads.length,
      capacity < loads[i]'(by omega) + loads[i + 1]'h) :
    loads.length ≤ ceilDouble loads.sum capacity := by
  sorry

end QuantaOverheadsDraft
