module
public import DiscoSmallDuplication.BiasDefs

@[expose] public noncomputable section

namespace DiscoSmallDuplication

/-- Reference contrasts AC versus AB and AD versus AB at common branch rates. -/
def commonGap (d k : ℝ) (reverse : Bool) : ℝ :=
  let pA := separation d (1/10)
  let pB := separation d 4
  let pC := separation d 1
  let pD := separation d 20
  k * Real.exp (-2*d) *
    (if reverse then (pA-pC)*(pB-pD) else (pA-pD)*(pC-pB))

end DiscoSmallDuplication
