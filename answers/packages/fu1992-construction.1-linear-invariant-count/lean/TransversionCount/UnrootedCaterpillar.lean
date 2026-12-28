import TransversionCount.Unrooted

/-! Closed count for the weak intersection on sequential caterpillars. -/

noncomputable section
open scoped BigOperators

namespace TransversionCount
namespace Packet

theorem univ_eq : (Finset.univ : Finset Packet) =
    {.z,.zy,.zr,.ze,.zey,.zer,.za,.e,.r,.y,.f} := by
  ext q
  cases q <;> simp

theorem sum_eq {M : Type*} [AddCommMonoid M] (f : Packet → M) :
    (∑ q, f q) = f .z+f .zy+f .zr+f .ze+f .zey+f .zer+f .za+f .e+f .r+f .y+f .f := by
  simp [univ_eq, add_assoc]

theorem caterpillar_step (n : ℕ) :
    leafStep (caterpillarCounts n) = caterpillarCounts (n+1) := by
  ext q
  cases q <;>
    simp [leafStep, caterpillarCounts, pow_succ, Nat.cast_add, Nat.cast_one] <;> ring

end Packet

namespace Tree

private theorem leaf_recursivePackets (q : Packet) :
    Tree.leaf.recursivePackets q =
      if q = .e ∨ q = .r ∨ q = .y ∨ q = .f then 1 else 0 := by
  cases q <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf_fork_packets (t : Tree) (q : Packet) :
    ((Tree.fork Tree.leaf t).recursivePackets q : ℚ) =
      Packet.leafStep (fun s => (t.recursivePackets s:ℚ)) q := by
  rw [recursivePackets]
  simp only [leaf_recursivePackets, Packet.sum_eq]
  cases q <;>
    simp [Packet.merge, Packet.leafStep, Nat.cast_add, Nat.cast_mul] <;> ring

/-- All eleven packet counts have explicit formulas along a rooted comb. -/
theorem comb_packet_counts (n : ℕ) (q : Packet) :
    ((comb n).recursivePackets q : ℚ) = Packet.caterpillarCounts (n+1) q := by
  induction n generalizing q with
  | zero =>
      rw [comb, leaf_recursivePackets]
      cases q <;> norm_num [Packet.caterpillarCounts]
  | succ n ih =>
      change ((Tree.fork Tree.leaf (comb n)).recursivePackets q:ℚ) =
        Packet.caterpillarCounts (n+1+1) q
      rw [leaf_fork_packets]
      have he : (fun s => ((comb n).recursivePackets s:ℚ)) =
          Packet.caterpillarCounts (n+1) := funext ih
      rw [he, Packet.caterpillar_step]

/-- Sequential-tree closed form for the exact all-edge-rootings intersection. -/
theorem weak_caterpillar_closed (n : ℕ) :
    (Module.finrank ℝ (comb n).WeakInvariantSpace:ℚ) = weakCaterpillarClosed (n+1) := by
  rw [weak_dimension_count]
  simp [weakCount, Packet.sum_eq, Packet.allows, comb_packet_counts,
    Packet.caterpillarCounts, weakCaterpillarClosed, pow_succ,
    Nat.cast_add, Nat.cast_one] <;> ring

end Tree
end TransversionCount
