import Mathlib

open MeasureTheory Filter Set
open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace TailRate

noncomputable def tailIntegral (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Ici x, f y

/-- The one-leading-coordinate part of the Evans--Matsen expression. -/
noncomputable def amplitude (lam x : ℝ) : ℝ :=
  Real.sqrt (2 * lam / Real.pi) / Real.sqrt x * Real.exp (-x / (2 * lam))

/-- The spectral multiplier contributed by the smaller eigenvalues. -/
noncomputable def spectralFactor {n : ℕ} (lam : ℝ) (w : Fin n → ℝ) : ℝ :=
  ∏ i, (Real.sqrt (1 - w i / lam))⁻¹

/-- The leading Hwang expression for eigenvalues lam and lam*(1-eps). -/
noncomputable def rankTwoLeading (lam eps x : ℝ) : ℝ :=
  amplitude lam x / Real.sqrt eps

/-- An actual quadratic-form tail event, not a surrogate score.  The obstruction
    applies to every probability measure, hence to the standard Gaussian pair. -/
noncomputable def rankTwoTail (mu : Measure (ℝ × ℝ)) (lam eps x : ℝ) : ℝ :=
  mu.real {z | x ≤ lam * z.1 ^ 2 + lam * (1 - eps) * z.2 ^ 2}

noncomputable def centering : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2/3, -1/3, -1/3; -1/3, 2/3, -1/3; -1/3, -1/3, 2/3]

noncomputable def starDepths (lam eps : ℝ) : Fin 3 → ℝ :=
  ![lam * (1 + eps / 2), lam * (1 - eps), lam * (1 - eps)]

noncomputable def centeredStar (lam eps : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  centering * Matrix.diagonal (starDepths lam eps) * centering

noncomputable def starMatrix (lam eps : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2*lam/3, -lam/3, -lam/3;
     -lam/3, 2*lam/3-lam*eps/2, -lam/3+lam*eps/2;
     -lam/3, -lam/3+lam*eps/2, 2*lam/3-lam*eps/2]

/-- Explicit analytic inputs.  In the Gaussian application, the density estimate
    is a cited theorem of Jaschke--Klueppelberg--Lindner; the reference-tail estimate
    is a cited Mills bound.  These facts are not asserted to be formalized here. -/
structure TailInputs (f g : ℝ → ℝ) (A C lam x : ℝ) : Prop where
  threshold_positive : 0 < x
  f_integrable : IntegrableOn f (Ici x)
  g_integrable : IntegrableOn g (Ici x)
  g_nonneg : ∀ y, x ≤ y → 0 ≤ g y
  density_error : ∀ y, x ≤ y → |f y - g y| ≤ C / Real.sqrt y * g y
  reference_positive : 0 < tailIntegral g x
  leading_positive : 0 < A
  reference_error : |tailIntegral g x / A - 1| ≤ lam / x

end TailRate
-- END SHARED DEFINITIONS
