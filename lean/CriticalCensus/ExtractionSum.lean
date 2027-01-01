module

public import CriticalCensus.Extraction

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem extract_probability {d : ℕ} {L : Frame d} {r : ℝ} (hr : 0 < r)
    {u : Vec d} (hu : onGrid L u) {P : Block d}
    (hp : ∀ y ∈ P.support, onGrid L (realPoint (projected y))) :
    let f := fun t => P.cavg (fun y => mode L r u (realPoint (projected y)) t)
    IntegrableOn f (window d r) ∧
    (∫ t in window d r, f t) = ((r^d * coefficient P u : ℝ) : ℂ) := by
  intro f
  have hi (y) (hy : y ∈ P.support) :=
    (extract_atom hr hu (hp y hy)).1.const_mul (P.weight y : ℂ)
  simp only [f, FinLaw.cavg, IntegrableOn]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi, coefficient, FinLaw.avg, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [integral_const_mul, (extract_atom hr hu (hp y hy)).2,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

end CriticalCensus
