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
