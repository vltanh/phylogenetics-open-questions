module
public import Drift.Main

public noncomputable section
namespace Drift

variable {A : Type} [Fintype A]

/-- The centered contrast of independent one-generation descendants has Gaussian
characteristic-function limit of variance 4 V_A on the sqrt(m) scale. -/
theorem gaussian_contrast (p : Law A) (left right : ℕ → Law A) (g : A → A → ℝ)
    (hs : ∀ i j, g i j = g j i)
    (hl : ∀ i, Filter.Tendsto (fun n => (left n).mass i) Filter.atTop (nhds (p.mass i)))
    (hr : ∀ i, Filter.Tendsto (fun n => (right n).mass i) Filter.atTop (nhds (p.mass i)))
    (u : ℝ) :
    Filter.Tendsto (fun m => charSample (left m) m (fun xs => charSample (right m) m (fun ys =>
      Complex.exp (Complex.I * (u : ℂ) * (Real.sqrt m : ℂ) *
        ((offspring m g xs - mean (left m) g - (offspring m g ys - mean (right m) g) : ℝ) : ℂ)))))
      Filter.atTop (nhds (Complex.exp ((-2 * additiveVariance p g * u^2 : ℝ) : ℂ))) := by
  sorry

end Drift
