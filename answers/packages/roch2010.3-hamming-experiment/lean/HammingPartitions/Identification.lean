module

public import HammingPartitions.Model

@[expose] public noncomputable section

namespace HammingPartitions

variable {m n k r : ℕ}

theorem hamming_identifies_partitions (x : Alignment n k r)
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hx : good x) : identified x := by
  sorry

end HammingPartitions
