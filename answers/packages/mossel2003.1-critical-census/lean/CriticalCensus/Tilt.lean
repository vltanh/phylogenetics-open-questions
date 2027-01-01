module

public import CriticalCensus.Density

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory ProbabilityTheory

def projection {d : ℕ} (V : Channel d) (a z : Vec d) : ℝ :=
  dotProduct a (V⁻¹.mulVec z) / Real.sqrt (form V⁻¹ a)

def gaussianMeasure {d : ℕ} (V : Channel d) : Measure (Vec d) :=
  volume.withDensity (fun z => ENNReal.ofReal (density V z))

theorem gaussian_ratio {d : ℕ} {V : Channel d} (hV : V.PosDef) (a z : Vec d) :
    density V (z-a) = Real.exp (dotProduct a (V⁻¹.mulVec z) - form V⁻¹ a / 2) *
      density V z := by
  sorry

theorem gaussian_mgf {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    {a : Vec d} (ha : a ≠ 0) (t : ℝ) :
    mgf (projection V a) (gaussianMeasure V) t = Real.exp (t^2/2) := by
  sorry

end CriticalCensus
