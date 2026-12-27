import AggregateSplits.Main

noncomputable section

open Filter MeasureTheory
open scoped BigOperators Classical ENNReal Topology
open AggregateSplits

namespace AggregateSplitsTarget

theorem null_envelope {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (hne : family.Nonempty) (hc : DistinctCompletions family)
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law] (t : ℝ) :
    sSup {r | ∃ μ : E → ℝ, NullSignal family μ ∧
        prob law {z | t < aggregate family (fun e => μ e + z e)} = r} =
      sSup {r | ∃ S ∈ family, prob law {z | t < offEnergy z S} = r} := by
  exact AggregateSplits.null_envelope family hne hc law t

theorem gaussian_mixture (q : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    prob (positiveSquareLaw q) A =
      ∑ j ∈ Finset.range (q + 1), (Nat.choose q j : ℝ) / (2 : ℝ)^q * prob (chiSquare j) A := by
  exact AggregateSplits.gaussian_mixture q A hA

theorem weighted_interval_dp (weights table : ℕ → ℕ → ℝ) (n i j : ℕ)
    (hB : BellmanMax weights table n) (hij : i < j) (hjn : j < n) :
    (∀ S, IntervalTriangulation i j S → ∑ e ∈ S, weights e.1 e.2 ≤ table i j) ∧
    (∃ S, IntervalTriangulation i j S ∧ ∑ e ∈ S, weights e.1 e.2 = table i j) := by
  exact AggregateSplits.weighted_interval_dp weights table n i j hB hij hjn

theorem aggregate_power {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (hne : family.Nonempty) (n : ℕ) (hn : 4 ≤ n)
    (hd : Fintype.card E = diagonalCount n) (huniform : UniformCard family (n - 3))
    (hcount : family.card ≤ 4^n) (μ : E → ℝ) (hμ : ∀ e, 0 ≤ μ e ∧ μ e ≤ 1)
    (α t : ℝ) (hα : 0 < α ∧ α < 1 / 2) (ht : 0 < t)
    (calibrated : prob (positiveSquareLaw (excludedCount n)) (Set.Ioi t) = α)
    (slack : 0 < powerSlack n α μ) :
    1 - Real.exp (-(5 / 2) * (1 - Real.log 2) * (n : ℝ)) -
      32 * (Fintype.card E : ℝ) / (powerSlack n α μ)^2 ≤
      prob (gaussianScores E) {z | t < aggregate family (fun e => μ e + z e)} := by
  exact AggregateSplits.aggregate_power family hne n hn hd huniform hcount μ hμ α t hα ht calibrated slack

theorem common_shift_bound {E : Type*} [Fintype E]
    (τ : ℝ) (test : (E → ℝ) → ℝ) (hmeas : Measurable test)
    (hvalues : ∀ z, 0 ≤ test z ∧ test z ≤ 1) :
    |(∫ z, test (fun e => z e + τ) ∂(gaussianScores E)) -
      (∫ z, test z ∂(gaussianScores E))| ≤
      Real.sqrt (Real.exp ((Fintype.card E : ℝ) * τ^2) - 1) := by
  exact AggregateSplits.common_shift_bound τ test hmeas hvalues

theorem pair_power_upper (crosses : ∀ n : ℕ, Fin (diagonalCount n) → Fin (diagonalCount n) → Prop)
    (τ u : ℕ → ℝ) (α : ℝ) (hα : 0 < α ∧ α < 1 / 2) (hτ : ∀ n, 0 ≤ τ n)
    (small : Tendsto (fun n => τ n * Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 0))
    (calibrated : ∀ n, 4 ≤ n → (normalCDF (u n))^(excludedCount n) = 1 - α) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      prob (gaussianScores (Fin (diagonalCount n)))
        {z | pairEvent (crosses n) (u n) (fun e => z e + τ n)} ≤
          1 - (1 - Real.log (1 - α)) * (1 - α) + ε := by
  exact AggregateSplits.pair_power_upper crosses τ u α hα hτ small calibrated

theorem confidence_coverage {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (s : ℕ) (hu : UniformCard family s)
    (S : Finset E) (hS : S ∈ family) (μ : E → ℝ) (ho : ∀ e ∉ S, μ e = 0)
    (hi : ∀ e ∈ S, 0 ≤ μ e) (t c γ η : ℝ) (ht : 0 < t) (hc : 0 < c)
    (cut : prob (positiveSquareLaw (Fintype.card E - s)) (Set.Ioi t) = γ)
    (interval : (2 * normalCDF c - 1)^s = 1 - η) :
    let p := prob (gaussianScores E) {z | ContainsTree family t c (fun e => μ e + z e) μ}
    (1 - γ) * (1 - η) ≤ p ∧
      ((∀ e ∈ S, 0 < μ e) → p = (1 - γ) * (1 - η)) := by
  exact AggregateSplits.confidence_coverage family s hu S hS μ ho hi t c γ η ht hc cut interval

theorem confidence_nonempty {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (hne : family.Nonempty) (y : E → ℝ) (t c : ℝ)
    (hc : 0 ≤ c) :
    (∃ μ, ContainsTree family t c y μ) ↔ aggregate family y ≤ t := by
  exact AggregateSplits.confidence_nonempty family hne y t c hc

end AggregateSplitsTarget
