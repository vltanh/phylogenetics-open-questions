module

public import CriticalCensus.Spectrum

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def column {d : ℕ} (M : Channel (d+1)) (n : ℕ) (j : Fin (d+1)) : Vec d :=
  fun i => (M^n) i.castSucc j - (M^n) (Fin.last d) j

theorem column_evolution {d : ℕ} {M : Channel (d+1)} (b : ℕ) (hM : Stochastic M)
    (n : ℕ) (j : Fin (d+1)) :
    ((dual b M)^n).mulVec (column M 0 j) = (Real.sqrt b)^n • column M n j := by
  sorry

theorem column_norm {d : ℕ} {M : Channel (d+1)} (hM : Stochastic M)
    (n : ℕ) (j : Fin (d+1)) : ‖column M n j‖ ≤ 1 := by
  sorry

end CriticalCensus
