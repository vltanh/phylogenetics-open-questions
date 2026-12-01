import MinSGTGap.Defs
namespace MinSGTGapChallenge
open MinSGTGap

section Target0
variable {A : Type*} [DecidableEq A]

theorem anchors_iff_rootSplit (t : MinSGTGap.Tree A) (old dummy : Finset A) (a₀ z₀ : A)
    (hv : Valid t) (hfull : leaves t = old ∪ dummy) (hdis : Disjoint old dummy)
    (ha : a₀ ∈ old) (hz : z₀ ∈ dummy) :
    Anchors t old dummy a₀ z₀ ↔ RootSplit t old dummy := by
  sorry

end Target0

section Target1
variable {A : Type*} [DecidableEq A]

theorem stretch_frontier_cost (K : ℕ) (address : A → Path) (t : MinSGTGap.Tree A)
    (h : ∀ a ∈ leaves t, address a ≠ []) (hroot : lca address t = []) :
    dlCost (stretch K ∘ address) t = dlCost address t + (K : ℤ) * (frontier address t).length := by
  sorry

end Target1

section Target2
variable {A : Type*} [DecidableEq A]

theorem completedTree_side_cost (n : ℕ) (address : A → Path) (t : MinSGTGap.Tree A)
    (h : ∀ a ∈ leaves t, address a ≠ []) (hroot : lca address t = []) :
    dlCost (fullAddress (n+1) address) (completedTree n t) =
      3 + dlCost address t + ((n+1 : ℕ) : ℤ) *
        ((sideFrontier address false t).length + (sideFrontier address true t).length) := by
  sorry

end Target2

section Target3
variable {V : Type*} [DecidableEq V]

theorem side_frontier_colorable (H : SimpleGraph V) (t : MinSGTGap.Tree (V × Bool))
    (address : V × Bool → Path) (hhead : ∀ v b, (address (v,b)).head? = some b)
    (ht : Valid t) (hg : GraphConsistent H t)
    (hfull : ∀ v b, (v,b) ∈ leaves t) (b : Bool) :
    Colorable H (sideFrontier address b t).length := by
  sorry

end Target3

section Target4
variable {V : Type*} [DecidableEq V]

theorem exists_color_witness [Fintype V] [Nonempty V]
    (H : SimpleGraph V) (address : V × Bool → Path)
    (hhead : ∀ v b, (address (v,b)).head? = some b)
    (k : ℕ) (color : V → Fin k) (hcolor : ProperColoring H color) :
    ∃ t : MinSGTGap.Tree (V × Bool), Valid t ∧ (∀ v b, (v,b) ∈ leaves t) ∧
      GraphConsistent H t ∧ lca address t = [] ∧ (frontier address t).length ≤ 2*k := by
  sorry

end Target4

section Target5
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem feasible_normalization (H : SimpleGraph V) (n : ℕ) (v₀ : V)
    (address : V × Bool → Path) (u : MinSGTGap.Tree (Sum (V × Bool) Path))
    (hu : FullFeasible H n v₀ u) :
    ∃ t : MinSGTGap.Tree (V × Bool), Valid t ∧ (∀ v b, (v,b) ∈ leaves t) ∧ GraphConsistent H t ∧
      dlCost (fullAddress (n+1) address) u = dlCost (fullAddress (n+1) address) (completedTree n t) := by
  sorry

end Target5

section Target6
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem candidate_extraction (H : SimpleGraph V) (n : ℕ) (v₀ : V)
    (address : V × Bool → Path) (hhead : ∀ v b, (address (v,b)).head? = some b)
    (u : MinSGTGap.Tree (Sum (V × Bool) Path)) (hu : FullFeasible H n v₀ u) :
    ∃ k : ℕ, Colorable H k ∧
      2 * ((n+1 : ℕ) : ℤ) * k + 3 ≤ dlCost (fullAddress (n+1) address) u := by
  sorry

end Target6

section Target7
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem chromatic_lower_bound (H : SimpleGraph V) (n : ℕ) (v₀ : V)
    (address : V × Bool → Path) (hhead : ∀ v b, (address (v,b)).head? = some b)
    (χ : ℕ) (hχ : ∀ k, Colorable H k → χ ≤ k)
    (u : MinSGTGap.Tree (Sum (V × Bool) Path)) (hu : FullFeasible H n v₀ u) :
    2 * ((n+1 : ℕ) : ℤ) * χ + 3 ≤ dlCost (fullAddress (n+1) address) u := by
  sorry

end Target7

section Target8
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem coloring_upper_witness (H : SimpleGraph V) (n : ℕ) (v₀ : V)
    (address : V × Bool → Path) (hhead : ∀ v b, (address (v,b)).head? = some b)
    (h : ℕ) (hdepth : ∀ v b, (address (v,b)).length ≤ h)
    (k : ℕ) (hk : Colorable H k) :
    ∃ u : MinSGTGap.Tree (Sum (V × Bool) Path), FullFeasible H n v₀ u ∧
      dlCost (fullAddress (n+1) address) u ≤
        2 * ((n+1 : ℕ) : ℤ) * k + (baseBound (Fintype.card V) h : ℤ) + 3 := by
  sorry

end Target8

section Target9
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem approximation_transfer (H : SimpleGraph V) (n : ℕ) (v₀ : V)
    (address : V × Bool → Path) (hhead : ∀ v b, (address (v,b)).head? = some b)
    (h : ℕ) (hdepth : ∀ v b, (address (v,b)).length ≤ h)
    (hamp : baseBound (Fintype.card V) h + 3 ≤ n+1)
    (χ : ℕ) (hχ : Colorable H χ) (α : ℝ) (hα : 0 ≤ α)
    (u : MinSGTGap.Tree (Sum (V × Bool) Path)) (hu : FullFeasible H n v₀ u)
    (happrox : ∀ w : MinSGTGap.Tree (Sum (V × Bool) Path), FullFeasible H n v₀ w →
      (dlCost (fullAddress (n+1) address) u : ℝ) ≤
        α * (dlCost (fullAddress (n+1) address) w : ℝ)) :
    ∃ k : ℕ, Colorable H k ∧ (k : ℝ) ≤ (3/2 : ℝ) * α * χ := by
  sorry

end Target9

section Target10
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem feasible_gene_count (H : SimpleGraph V) (n : ℕ) (v₀ : V)
    (u : MinSGTGap.Tree (Sum (V × Bool) Path)) (hu : FullFeasible H n v₀ u) :
    (leaves u).card = 2 * Fintype.card V + 2 * (n+1) := by
  sorry

end Target10

end MinSGTGapChallenge
