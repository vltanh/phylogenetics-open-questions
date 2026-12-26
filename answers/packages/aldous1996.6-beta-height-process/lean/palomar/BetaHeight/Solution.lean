module
public import BetaHeight.Transfer
public noncomputable section

namespace BetaHeightChallenge
open BetaHeight Filter MeasureTheory
open scoped Topology

theorem same_knot (n i : ℕ) (hn : 0<n) (hi : i≤n) :
    (n : ℝ) * ((i:ℝ)/n)/(n+1) = (i:ℝ)/(n+1) :=
  BetaHeight.same_knot n i hn hi

theorem same_cell (n i : ℕ) (a b t : ℝ) :
    cell (n+1) i a b ((n:ℝ)*t/(n+1)) = cell n i a b t :=
  BetaHeight.same_cell n i a b t

theorem mesh_error (n : ℕ) : dist (clock n) (ContinuousMap.id Interval) ≤ 1/((n:ℝ)+1) :=
  BetaHeight.mesh_error n

theorem mesh_tends : Tendsto clock atTop (𝓝 (ContinuousMap.id Interval)) :=
  BetaHeight.mesh_tends

theorem original_grid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (B : ℕ → Ω → Curve) (H : Ω → Curve)
    (hm : ∀ n, AEStronglyMeasurable (B n) μ)
    (published : TendstoInMeasure μ B atTop H) :
    TendstoInMeasure μ (fun n ω => (B n ω).comp (clock n)) atTop H :=
  BetaHeight.original_grid μ B H hm published

theorem aldous_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (β : ℝ) (B : ℕ → Ω → Curve) (H : Ω → Curve)
    (hm : ∀ n, AEStronglyMeasurable (fun ω => scaled β n (B n ω)) μ)
    (published : TendstoInMeasure μ (fun n ω => scaled β n (B n ω)) atTop H) :
    TendstoInMeasure μ (fun n ω => scaled β n ((B n ω).comp (clock n))) atTop H :=
  BetaHeight.aldous_limit μ β B H hm published

theorem observables {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : ℕ → Ω → Curve) (H : Ω → Curve)
    (hm : ∀ n, AEStronglyMeasurable (A n) μ)
    (h : TendstoInMeasure μ A atTop H) (F : Curve → E) (hF : Continuous F) :
    TendstoInMeasure μ (fun n ω => F (A n ω)) atTop (fun ω => F (H ω)) :=
  BetaHeight.observables μ A H hm h F hF

theorem small_perturbation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A D : ℕ → Ω → Curve) (H : Ω → Curve) (η : ℕ → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (A n) μ) (hd : ∀ n, AEStronglyMeasurable (D n) μ)
    (hη : Tendsto η atTop (𝓝 0)) (near : ∀ n ω, dist (D n ω) (A n ω) ≤ η n)
    (ha : TendstoInMeasure μ A atTop H) : TendstoInMeasure μ D atTop H :=
  BetaHeight.small_perturbation μ A D H η hm hd hη near ha

end BetaHeightChallenge
