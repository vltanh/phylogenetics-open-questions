module

public import FullTripletDP.ChainDefs
public import FullTripletDP.Certificates

@[expose] public section

namespace FullTripletDP

theorem mass_append (x y : Arm) : mass (x ++ y) = mass x + mass y := by
  simp [mass]

theorem gains_append (x y : Arm) : gains (x ++ y) = gains x + gains y := by
  simp [gains]

theorem pairs_append (x y : Arm) :
    pairs (x ++ y) = pairs x + pairs y + mass x * mass y := by
  have h := pairs_partition ((x ++ y).map Prod.fst)
  rw [List.map_append, List.sum_append, choose2_add, pairs_partition, pairs_partition,
    List.map_append, List.sum_append] at h
  unfold pairs mass
  rw [List.map_append]
  omega

theorem pairs_perm (x y : Arm) (h : x.Perm y) : pairs x = pairs y := by
  have hx := pairs_partition (x.map Prod.fst)
  have hy := pairs_partition (y.map Prod.fst)
  rw [(h.map Prod.fst).sum_eq, ((h.map Prod.fst).map choose2).sum_eq] at hx
  unfold pairs
  omega

theorem leaves_stats (s : ℕ) :
    mass (leaves s) = s ∧ gains (leaves s) = 0 ∧ pairs (leaves s) = choose2 s := by
  have h := pairs_partition ((leaves s).map Prod.fst)
  simp [leaves, List.sum_replicate, choose2] at h
  simp [leaves, mass, gains, pairs, List.sum_replicate, h]

theorem fold_size (g : Block) : g.fold.size = g.size := by
  cases g <;>
    simp [Frame.size, Block.fold, Block.size, Block.sides, massTotal, Side.mass,
      Side.sizes, mass] <;> ring

theorem fold_perm (g : Block) : g.children.Perm g.fold.bag := by
  cases g <;> simp [Block.fold, Frame.bag, Block.children, Block.sides]
  rename_i u v x y z w
  have hp : (u ++ v ++ (x ++ y)).Perm (x ++ y ++ (u ++ v)) := List.perm_append_comm
  simpa [List.append_assoc] using hp.append_right (z ++ [w])

set_option maxHeartbeats 12000000 in
/-- The discrepancy from each probe table is a nonnegative polynomial. -/
theorem fold_gain (g : Block) : g.fold.value = g.excess + g.margin := by
  cases g <;>
    simp [Block.fold, Frame.value, mixed, Block.margin, mass_append, pairs_append,
      gains_append] <;>
    simp [Block.excess, Block.index, Block.sides, extraCount, sideSum, sidePairs, Side.mass,
      Side.gain, Side.outerPairs, Side.sizes, mass, gains, pairs, pairMass, tableAt,
      coefficient_certificate, expectedTables, List.getD] <;> ring


theorem block_count (g : Block) :
    rawCount (tableAt g.index) g.sides = choose3 g.size + g.excess := by
  exact compositional_count _ _

end FullTripletDP
