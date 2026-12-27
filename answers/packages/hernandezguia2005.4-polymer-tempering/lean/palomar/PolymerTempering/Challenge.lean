module
public import PolymerTempering.Defs

@[expose] public section

open scoped BigOperators
open MeasureTheory Finset

namespace PolymerTempering

theorem local_reverse {d : ℕ} {x y : Alignment d}
    (h : LocalEdit x y) : LocalEdit y x := by
  sorry

theorem gibbs_normalizes {X : Type*} [Fintype X] [Nonempty X] (cost : X → ℝ) (β : ℝ) :
    (∑ x, gibbs cost β x) = 1 := by
  sorry

theorem balanced_stationary {X : Type*} [Fintype X] (π : X → ℝ) (P : Kernel X)
    (stochastic : Markov P) (balance : Balanced π P) (y : X) :
    advance π P y = π y := by
  sorry

theorem exchange_balance {X : Type*} [Fintype X] (cost : X → ℝ)
    (β γ : ℝ) (x y : X) :
    gibbs cost β x * gibbs cost γ y * swapAccept β γ (cost x) (cost y) =
    gibbs cost β y * gibbs cost γ x * swapAccept β γ (cost y) (cost x) := by
  sorry

theorem histogram_step (sub : ℕ → ℕ → ℤ) (gap δ : ℤ)
    (i j n m : ℕ) (r : GapRun) (e : ℤ) (hnm : n + m > 0) :
    suffixHistogram sub gap δ i j n m r e =
      ∑ s ∈ (Finset.univ : Finset Step).filter (fun s => stepX s ≤ n ∧ stepY s ≤ m),
        suffixHistogram sub gap δ (i + stepX s) (j + stepY s) (n - stepX s)
          (m - stepY s) (nextRun r s) (e - transitionWeight sub gap δ i j r s) := by
  sorry

theorem swap_overlap {X : Type*} [Fintype X] (cost : X → ℝ) (β γ : ℝ)
    (ord : β ≤ γ) :
    swapMean cost β γ =
      ∑ x, ∑ y, gibbs cost β x * gibbs cost γ y *
        (if cost x < cost y then 2 else if cost x = cost y then 1 else 0) := by
  sorry

theorem swap_total_variation {X : Type*} [Fintype X] [Nonempty X]
    (cost : X → ℝ) (β γ : ℝ) :
    swapMean cost β γ = 1 - twoLawTV (gibbs cost β) (gibbs cost γ) := by
  sorry

theorem greedy_grid_optimal (eligible : ℕ → ℕ → Prop) (last : ℕ)
    (monotoneHot : ∀ i j k, i ≤ j → j < k → eligible i k → eligible j k)
    (path : List ℕ) (hfirst : path.head? = some 0) (hlast : path.getLast? = some last)
    (hpath : feasibleGrid eligible last path) :
    ∃ grid : List ℕ, grid.head? = some 0 ∧ grid.getLast? = some last ∧
      greedyGrid eligible last grid ∧ grid.length ≤ path.length := by
  sorry

theorem gate_necessary (n : ℕ) {x y : Route n} (hlocal : PairNeighbor x.val y.val)
    (hx : ww n x.val = 0) (hy : 0 < ww n y.val) :
    aa n x.val = 0 := by
  sorry

theorem pointwise_swap (n : ℕ) {x y : Route n} {β γ : ℝ}
    (hn : 0 < n) (hβγ : β ≤ γ) (hstep : γ - β ≤ 1 / (23 * (n : ℝ))) :
    Real.exp (-1) ≤ swapAccept β γ (pamCost n x.val) (pamCost n y.val) := by
  sorry

end PolymerTempering
