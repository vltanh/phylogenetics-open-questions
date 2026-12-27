module
public import DiscoCount.Defs

@[expose] public noncomputable section

namespace DiscoCount

theorem filtered_quartet_violation :
    let d := filteredDistance attach5 survive5
    d 0 1 + d 3 4 = 4 ∧ d 0 3 + d 1 4 = 77/12 ∧
      d 0 4 + d 1 3 = 32/5 := by
  decide +kernel

theorem filtered_bme_improving_nni :
    let d := filteredDistance attach6 survive6
    bmeScore swapped6 d - bmeScore attach6 d =
      (-4080222881697 : ℚ) / 164961142040000 ∧
      bmeScore swapped6 d - bmeScore attach6 d < -1/50 := by
  decide +kernel

end DiscoCount
