import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace CoherentLogDet

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Freq (ι : Type) := Matrix ι ι ℝ

def stochastic (p : Freq ι) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧ ∀ i, ∑ j, p i j = 1

noncomputable def compose (π : ι → ℝ) (p : Freq ι) : ι → ℝ :=
  fun j => ∑ i, π i * p i j

noncomputable def pairTable (π : ι → ℝ) (p q : Freq ι) : Freq ι :=
  p.transpose * Matrix.diagonal π * q

noncomputable def descendants (f p q : Freq ι) : Freq ι :=
  p.transpose * f * q

noncomputable def edgeWeight (fParent fChild trans : Freq ι) : ℝ :=
  Real.log (fChild.det / (trans.det ^ 2 * fParent.det)) / (2 * Fintype.card ι : ℝ)

noncomputable def rowMargin (a : Freq ι) : ι → ℝ :=
  fun i => ∑ j, a i j

noncomputable def colMargin (a : Freq ι) : ι → ℝ :=
  fun j => ∑ i, a i j

noncomputable def logDet (a : Freq ι) : ℝ :=
  (-Real.log a.det +
    ((∑ i, Real.log (rowMargin a i)) + ∑ j, Real.log (colMargin a j)) / 2) /
    Fintype.card ι

noncomputable def hessian (a z : Freq ι) : ℝ :=
  (Matrix.trace ((a⁻¹ * z) ^ 2) -
    ((∑ i, (rowMargin z i / rowMargin a i) ^ 2) +
      ∑ j, (colMargin z j / colMargin a j) ^ 2) / 2) / Fintype.card ι

noncomputable def matchProbability (sameComposition crossCherry : Bool) : ℝ :=
  (1 / 4 : ℝ) + (if sameComposition then 1 / 128 else -(1 / 128)) +
    (1 / 8) * (if crossCherry then 31 / 32 else 1)

noncomputable def jcFromMatch (x : ℝ) : ℝ :=
  -Real.log (1 - 4 / 3 * (1 - x))

end CoherentLogDet
