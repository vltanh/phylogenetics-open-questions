module
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace BetaHeight
open Filter MeasureTheory
open scoped Topology

abbrev Interval := Set.Icc (0 : ℝ) 1
abbrev Curve := C(Interval, ℝ)

/-- Rescale the horizontal axis from the i/n convention to i/(n+1). -/
def clock (n : ℕ) : C(Interval, Interval) where
  toFun t := ⟨(n : ℝ)*t.val/(n+1), div_nonneg (mul_nonneg (Nat.cast_nonneg _) t.2.1)
    (by positivity), (div_le_iff₀ (by positivity)).mpr (by
      nlinarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr t.2.2)])⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- Affine extension of the segment from i/m to (i+1)/m with endpoint values a,b. -/
def cell (m i : ℕ) (a b t : ℝ) : ℝ := a + ((m:ℝ)*t-i)*(b-a)

/-- Aldous's vertical normalization. The theorem is asymptotic in positive n. -/
def scaled (β : ℝ) (n : ℕ) (h : Curve) : Curve := (n : ℝ) ^ (β+1) • h

end BetaHeight
-- END SHARED DEFINITIONS

namespace BetaHeightChallenge
open BetaHeight Filter MeasureTheory
open scoped Topology

theorem same_knot (n i : ℕ) (hn : 0<n) (hi : i≤n) :
    (n : ℝ) * ((i:ℝ)/n)/(n+1) = (i:ℝ)/(n+1) := by sorry

theorem same_cell (n i : ℕ) (a b t : ℝ) :
    cell (n+1) i a b ((n:ℝ)*t/(n+1)) = cell n i a b t := by sorry

theorem mesh_error (n : ℕ) : dist (clock n) (ContinuousMap.id Interval) ≤ 1/((n:ℝ)+1) := by sorry

theorem mesh_tends : Tendsto clock atTop (𝓝 (ContinuousMap.id Interval)) := by sorry

theorem original_grid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (B : ℕ → Ω → Curve) (H : Ω → Curve)
    (hm : ∀ n, AEStronglyMeasurable (B n) μ)
    (published : TendstoInMeasure μ B atTop H) :
    TendstoInMeasure μ (fun n ω => (B n ω).comp (clock n)) atTop H := by sorry

theorem aldous_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (β : ℝ) (B : ℕ → Ω → Curve) (H : Ω → Curve)
    (hm : ∀ n, AEStronglyMeasurable (fun ω => scaled β n (B n ω)) μ)
    (published : TendstoInMeasure μ (fun n ω => scaled β n (B n ω)) atTop H) :
    TendstoInMeasure μ (fun n ω => scaled β n ((B n ω).comp (clock n))) atTop H := by sorry

theorem observables {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : ℕ → Ω → Curve) (H : Ω → Curve)
    (hm : ∀ n, AEStronglyMeasurable (A n) μ)
    (h : TendstoInMeasure μ A atTop H) (F : Curve → E) (hF : Continuous F) :
    TendstoInMeasure μ (fun n ω => F (A n ω)) atTop (fun ω => F (H ω)) := by sorry

theorem small_perturbation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A D : ℕ → Ω → Curve) (H : Ω → Curve) (η : ℕ → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (A n) μ) (hd : ∀ n, AEStronglyMeasurable (D n) μ)
    (hη : Tendsto η atTop (𝓝 0)) (near : ∀ n ω, dist (D n ω) (A n ω) ≤ η n)
    (ha : TendstoInMeasure μ A atTop H) : TendstoInMeasure μ D atTop H := by sorry

end BetaHeightChallenge
