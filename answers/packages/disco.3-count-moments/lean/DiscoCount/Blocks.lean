module
public import DiscoCount.BlockDefs

@[expose] public noncomputable section

namespace DiscoCount

theorem block_quartet_violation :
    let d := blockDistance
    d 0 2 = 3 ∧ d 3 4 = 3 ∧ d 2 3 = 15/7 ∧
      d 0 4 = 7/2 ∧ d 0 3 = 22/7 ∧ d 2 4 = 22/7 ∧
      d 0 4 + d 2 3 < d 0 2 + d 3 4 ∧ d 0 2 + d 3 4 < d 0 3 + d 2 4 := by
  decide +kernel

theorem block_bme_improving_nni :
    let d := blockDistance
    bmeScore attach6 d = 447/56 ∧ threeCherryBme d = 221/28 ∧
      threeCherryBme d - bmeScore attach6 d = -5/56 ∧
      threeCherryBme d < bmeScore attach6 d := by
  decide +kernel

end DiscoCount
