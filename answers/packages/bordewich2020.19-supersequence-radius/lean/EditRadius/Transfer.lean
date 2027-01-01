module

public import EditRadius.Rolling

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem transfer_distance {W : Word} {A : Finset ℕ} {r : ℕ} {s t z : List Event}
    (hs : legal W.length A 0 s) (ht : legal W.length A 0 t)
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (opt : s.length = lev W (write 0 W s)) (size : s.length ≤ r)
    (hp : profile (partitionGrid W r) r W none s = profile (partitionGrid W r) r W none t)
    (hk : traceKeys (partitionGrid W r) 0 s ∩ query (partitionGrid W r) r z ⊆
      traceKeys (partitionGrid W r) 0 t)
    (d : lev (write 0 W s) (write 0 W z) ≤ r) :
    lev (write 0 W t) (write 0 W z) ≤ lev (write 0 W s) (write 0 W z) := by
  sorry

theorem anchor_transfers (W : Word) (A : Finset ℕ) (r : ℕ) (X : Word) :
    transfers (partitionGrid W r) r W A X := by
  sorry

end EditRadius
