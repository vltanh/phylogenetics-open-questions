module

public import Bicomb.AllocationThreshold

@[expose] public noncomputable section

namespace Bicomb

/-- The prescribed-pair test controls the balanced quartet probability. -/
theorem bicomb_stability {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hb : BicombSupport p) (ε : ℝ)
    (h₆ : |15 * rootError p (Finset.range 6) (Finset.range 2)| ≤ ε)
    (h₇ : |21 * rootError p (Finset.range 7) (Finset.range 2)| ≤ ε) :
    min (bMass p (Finset.range 4)) |bMass p (Finset.range 4) - 1/5| ≤ 9 * ε := by
  apply (profileOf hp he hs hb).stability ε
  · have h := residual_prescribed_pair hp he hs hb (x := Finset.range 6)
      (c := Finset.range 2) (by decide) (by decide) (by decide)
    norm_num [Nat.choose] at h
    rwa [h]
  · have h := residual_prescribed_pair hp he hs hb (x := Finset.range 7)
      (c := Finset.range 2) (by decide) (by decide) (by decide)
    norm_num [Nat.choose] at h
    rwa [h]

end Bicomb
