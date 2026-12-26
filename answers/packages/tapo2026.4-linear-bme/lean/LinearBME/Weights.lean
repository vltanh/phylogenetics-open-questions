module

public import LinearBME.Defs

public section

namespace LinearBME

theorem pairWeight_succ (p : ℕ) : pairWeight (p + 1) = pairWeight p / 2 := by
  unfold pairWeight
  rw [pow_succ]
  ring

theorem added_tip_weight (d : ℕ) : pairWeight (d + 2) = sideMass d / 2 := by
  unfold pairWeight sideMass
  rw [pow_add]
  norm_num
  ring

theorem crossed_pair_weight (d h : ℕ) :
    pairWeight (d + h + 2) = sideMass d * sideMass h / 2 := by
  rw [added_tip_weight]
  simp [sideMass, pow_add, mul_comm]

end LinearBME
