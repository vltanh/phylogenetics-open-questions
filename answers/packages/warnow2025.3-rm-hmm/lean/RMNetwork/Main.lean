module
public import RMNetwork.Consistent
public import RMNetwork.Eventual
public import RMNetwork.Signs
public import RMNetwork.Decoder
public import RMNetwork.Optimal
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMLogDet
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical

theorem tableRecovery
    {Ω Topology : Type*} [MeasurableSpace Ω] {n k B : ℕ} {size : ℕ → ℕ}
    (taxa : 3 ≤ n) (alphabet : 2 ≤ k)
    (sizes : ∀ j, 1 ≤ size j ∧ size j ≤ B)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (locus : Loci Ω size n k) (meas : ∀ j, Measurable (locus j))
    (indep : iIndepFun (fun j ω => locus j ω) μ)
    (target : Pair n → Table k) (tables : ∀ e, probabilityTable (target e))
    (key : Triple n → Shape)
    (source : ∀ t, realizesShape (fun j => (target (triplePair t j)).det) (key t))
    (rows : List ((Triple n → Shape) × Topology)) (truth : Topology)
    (hit : (key,truth) ∈ rows)
    (unique : ∀ v, (key,v) ∈ rows → v = truth)
    (bias : ∀ᶠ L in atTop, ∀ e i h, |(∫ ω, pooled locus L ω e i h ∂μ) - target e i h| ≤
      tolerance L / (8 * ((k:ℝ) / (k:ℝ)^(k-1)))) :
    ∀ᵐ ω ∂μ, ∀ᶠ L in atTop, estimate locus (lookupKey rows) L ω = some truth := by
  obtain ⟨Δ,gap⟩ := finiteGap target
  exact strongImproved taxa alphabet sizes μ locus meas indep target tables key
    (fun t => tripleRead _ _ (source t)) (lookupKey rows) truth
    (lookupCorrect rows key truth hit unique) Δ gap bias

end RMLogDet
