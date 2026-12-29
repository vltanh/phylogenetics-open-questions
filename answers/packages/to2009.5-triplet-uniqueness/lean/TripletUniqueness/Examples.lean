module

public import TripletUniqueness.Degrees

@[expose] public section
namespace TripletUniqueness

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem sample_count :
    netCount false sampleProfile 5 sampleTaxa = 1 ∧
    netCount true sampleProfile 5 sampleTaxa = 3 := by
  decide +kernel

theorem orientation_selects_min {U L : Taxa}
    (hU : U.Nonempty) (hL : L ⊆ U) :
    orientation U L ↔ U.min' hU ∈ L := by
  constructor
  · rintro ⟨x,hx,hmin⟩
    have hxU := hL hx
    have h := le_antisymm (hmin _ (Finset.min'_mem U hU)) (Finset.min'_le U x hxU)
    rwa [← h]
  · intro h
    exact ⟨_,h, fun y hy => Finset.min'_le U y hy⟩

end TripletUniqueness
