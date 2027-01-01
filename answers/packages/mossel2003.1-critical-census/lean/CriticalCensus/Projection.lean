module

public import CriticalCensus.Tilt

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory ProbabilityTheory

theorem projection_law {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    {a : Vec d} (ha : a ≠ 0) :
    (gaussianMeasure V).map (projection V a) = gaussianReal 0 1 := by
  have hmgf : mgf id (gaussianReal 0 1) = mgf (projection V a) (gaussianMeasure V) := by
    funext t
    rw [mgf_id_gaussianReal, gaussian_mgf hd hV ha]
    simp
  have : IsProbabilityMeasure (gaussianMeasure V) := by
    rw [isProbabilityMeasure_iff_real, ← mgf_zero' (X := projection V a), ← hmgf, mgf_zero]
  have hproj : Continuous (projection V a) :=
    (continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id)).div_const _
  have hcomplex : complexMGF id (gaussianReal 0 1) =
      complexMGF (projection V a) (gaussianMeasure V) := by
    funext z
    exact eqOn_complexMGF_of_mgf hmgf (x := z) (by simp)
  simpa using (Measure.ext_of_complexMGF_eq aemeasurable_id hproj.aemeasurable hcomplex).symm

end CriticalCensus
