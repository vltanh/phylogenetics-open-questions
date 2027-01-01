module

public import ReversibleGamma.Spectra
public import ReversibleGamma.Analysis

@[expose] public noncomputable section

namespace ReversibleGamma

/-- The two by three grid of Chai and Housworth, with unknown spacing in both models. -/
theorem grid_rates (r s : Rates) {x y z u v w A B : ℝ}
    (hx : 0 < x) (hy : x < y) (hz : y < z) (hu : 0 < u) (hv : u < v) (hw : v < w)
    (ha : 1 < A) (hb : 1 < B)
    (e₁ : ratePair r A x = ratePair s B u) (e₂ : ratePair r A y = ratePair s B v)
    (e₃ : ratePair r A z = ratePair s B w) : r = s := by
  sorry

end ReversibleGamma
