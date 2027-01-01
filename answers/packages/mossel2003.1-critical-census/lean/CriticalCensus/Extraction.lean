module

public import CriticalCensus.Cubature
public import CriticalCensus.Product

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def window (d : ℕ) (r : ℝ) : Set (Vec d) := {t | inDomain r t}

def mode {d : ℕ} (L : Frame d) (r : ℝ) (u v t : Vec d) : ℂ :=
  wave (dotProduct (r⁻¹ • t) (L (v-u)))

def coefficient {d : ℕ} (P : Block d) (u : Vec d) : ℝ :=
  P.avg (fun y => if realPoint (projected y) = u then 1 else 0)

theorem extract_atom {d : ℕ} {L : Frame d} {r : ℝ} (hr : 0 < r)
    {u v : Vec d} (hu : onGrid L u) (hv : onGrid L v) :
    IntegrableOn (mode L r u v) (window d r) ∧
    (∫ t in window d r, mode L r u v t) =
      ((r^d * (if v = u then 1 else 0) : ℝ) : ℂ) := by
  sorry

theorem window_measurable (d : ℕ) (r : ℝ) : MeasurableSet (window d r) := by
  sorry

end CriticalCensus
