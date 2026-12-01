module
public import WidthHeight.Main
public noncomputable section
namespace WidthHeightChallenge
open WidthHeight Filter Topology
open scoped BigOperators

theorem model_counts (n : ℕ) (hn : 2 ≤ n) :
    total .yule n = (n-1).factorial ∧ total .uniform n * n = (2*n-2).choose (n-1) := by
  apply WidthHeight.model_counts <;> assumption

theorem uniform_transfer (n c h : ℕ) (hn : 2 ≤ n) :
    slots c h 1 (n-1) = capHist .uniform n c h := by
  apply WidthHeight.uniform_transfer <;> assumption

theorem split_transfer (M : Model) (n c h : ℕ) (hn : 2 ≤ n) :
    frontier M c (3*n+2) true [n] [] h = capHist M n c h := by
  apply WidthHeight.split_transfer <;> assumption

theorem moment_formula (M : Model) (n : ℕ) (hn : 2 ≤ n) :
    mean M n = raw M n 1 ∧ varR M n = raw M n 2 - (raw M n 1)^2 := by
  apply WidthHeight.moment_formula <;> assumption

theorem four_leaves :
    mean .uniform 4 = 14/15 ∧ varR .uniform 4 = 64/225 ∧
    mean .yule 4 = 10/9 ∧ varR .yule 4 = 32/81 := by
  apply WidthHeight.four_leaves <;> assumption

theorem deterministic_bound (t : Tree) (ht : 2 ≤ t.size) :
    t.ratio ≤ 2*(t.width : ℝ)^2 / (2*(t.size : ℝ)-1) := by
  apply WidthHeight.deterministic_bound <;> assumption

theorem frontier_state_bound :
    ∃ C > (0 : ℝ), ∀ n : ℕ, (frontierStates n).Finite ∧
      ((frontierStates n).ncard : ℝ) ≤ Real.exp (C * Real.sqrt n) := by
  apply WidthHeight.frontier_state_bound <;> assumption

theorem uniform_ratio_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Fin 3 → ℝ → Ω → ℝ)
    (hB : StandardBridges P B) (x : ℝ)
    (hx : P {ω | limitRatio B ω = x} = 0) :
    Tendsto (fun n => average .uniform n (fun t => if t.ratio ≤ x then 1 else 0))
      atTop (𝓝 ((P {ω | limitRatio B ω ≤ x}).toReal)) := by
  apply WidthHeight.uniform_ratio_law <;> assumption

theorem uniform_moment_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Fin 3 → ℝ → Ω → ℝ)
    (hB : StandardBridges P B) (p : ℝ) (hp : 0 < p) :
    Tendsto (fun n => average .uniform n (fun t => t.ratio ^ p)) atTop
      (𝓝 (∫ ω, (limitRatio B ω) ^ p ∂P)) := by
  apply WidthHeight.uniform_moment_limit <;> assumption

theorem uniform_limits {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Fin 3 → ℝ → Ω → ℝ)
    (hB : StandardBridges P B) :
    let a := ∫ ω, limitRatio B ω ∂P
    let b := ∫ ω, (limitRatio B ω - a)^2 ∂P
    1/2 < a ∧ 0 < b ∧ Tendsto (varR .uniform) atTop (𝓝 b) := by
  apply WidthHeight.uniform_limits <;> assumption

theorem yule_mean (c : ℝ) (hc : 2 < c) (hroot : c * Real.log (2 * Real.exp 1 / c) = 1) :
    let β := 3 / (2 * Real.log (c/2))
    ∃ K > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let L := Real.log n
      |mean .yule n * c * Real.sqrt Real.pi * L ^ (3/2 : ℝ) / n -
        1 - β * Real.log L / (c*L)| ≤ K/L := by
  apply WidthHeight.yule_mean <;> assumption

theorem yule_variance :
    ∃ K > (0 : ℝ), ∀ᶠ n : ℕ in atTop, varR .yule n ≤ K * (n : ℝ)^2 / (Real.log n)^5 := by
  apply WidthHeight.yule_variance <;> assumption
end WidthHeightChallenge
