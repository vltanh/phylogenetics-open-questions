module
public import DiscoCount.RareDefs

@[expose] public noncomputable section

namespace DiscoCount

theorem rare_den_pos (clamp : Bool) (i j : ℕ) (hij : i < j) (hj : j < 4) :
    0 < rareDen clamp false i j := by
  cases clamp <;> interval_cases j <;> interval_cases i <;> decide +kernel

theorem rare_coefficients (clamp mean : Bool) :
    rareG (rareBase clamp mean) = 0 ∧ rareH (rareBase clamp mean) = 0 ∧
    rareG (rareSlope clamp mean) = (if clamp then (if mean then 233/512 else 105/256)
      else if mean then 1/64 else 13/256) ∧
    rareH (rareSlope clamp mean) = (if clamp then (if mean then -5/512 else -35/512)
      else if mean then -3/32 else -5/256) := by
  cases clamp <;> cases mean <;> decide +kernel

end DiscoCount
