import QuartetAttraction.Main

open Filter QuartetAttraction
open scoped BigOperators

namespace QuartetAttractionChallenge

theorem folded_formula (v : State) (i : Fin 4) :
    directFolded v i = folded v i :=
  QuartetAttraction.folded_formula v i

theorem exact_example :
    Regime exampleB ∧ barrier exampleB = 27/32 ∧
    optimum exampleB = ![7/10, 7/10, 11/17, 1/3] :=
  QuartetAttraction.exact_example

theorem component_chart (n : Counts) (hn : Regime n) (s : Bool) :
    IsOpen (momentZone n) ∧ Convex ℝ (momentZone n) ∧
    Set.BijOn (chart s) (momentZone n ×ˢ Set.Icc 0 1) (zone n s) ∧
    ContinuousOn (chart s) (momentZone n ×ˢ Set.Icc 0 1) ∧
    ContinuousOn (fun v => (moments v, allocation v)) (zone n s) ∧
    (∀ p ∈ momentZone n ×ˢ Set.Icc 0 1, (moments (chart s p), allocation (chart s p)) = p) :=
  QuartetAttraction.component_chart n hn s

theorem maximizing_intervals (n : Counts) (hn : Regime n) :
    above n = zone n true ∪ zone n false ∧ Disjoint (zone n true) (zone n false) ∧
    (∀ s, IsPathConnected (zone n s)) ∧
    (∀ v ∈ cube, likelihood n v ≤ maximum n) ∧
    (∀ s, ridge n s = (fun λ => chart s (optimum n, λ)) '' Set.Icc 0 1) :=
  QuartetAttraction.maximizing_intervals n hn

theorem exact_bottleneck (n : Counts) (hn : Regime n)
    (p q : State) (hp : p ∈ ridge n true) (hq : q ∈ ridge n false) :
    (∀ γ, Joins p q γ → ∃ t ∈ Set.Icc (0 : ℝ) 1,
      likelihood n (γ t) ≤ barrier n * maximum n) ∧
    (∃ γ, Joins p q γ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      barrier n * maximum n ≤ likelihood n (γ t)) :=
  QuartetAttraction.exact_bottleneck n hn p q hp hq

theorem projected_attraction (n : Counts) (hn : Regime n) (step : ℝ)
    (hstep : 0 < step) (hbound : step ≤ 1 / (5 * (sites n : ℝ)^2))
    (s : Bool) (v : State) (hv : v ∈ zone n s) :
    (∃ limit ∈ ridge n s,
      Tendsto (fun i : ℕ => Function.iterate (projected n step) i v) atTop (nhds limit)) ∧
    (∀ (i : ℕ) (t : ℝ), t ∈ Set.Icc 0 1 →
      segment (Function.iterate (projected n step) i v)
        (Function.iterate (projected n step) (i+1) v) t ∈ zone n s) :=
  QuartetAttraction.projected_attraction n hn step hstep hbound s v hv

theorem moment_attraction (n : Counts) (hn : Regime n) (w : ℝ) (hw : 0 < w)
    (hw₁ : w ≤ 1) (s : Bool) (v : State) (hv : v ∈ zone n s) :
    (∀ i : ℕ, Function.iterate (chartAdvance n s w) i v ∈ zone n s) ∧
    Tendsto (fun i : ℕ => Function.iterate (chartAdvance n s w) i v) atTop
      (nhds (chart s (optimum n, allocation v))) :=
  QuartetAttraction.moment_attraction n hn w hw hw₁ s v hv

end QuartetAttractionChallenge
