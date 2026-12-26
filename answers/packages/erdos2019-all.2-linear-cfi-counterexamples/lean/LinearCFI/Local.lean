import LinearCFI.Defs

/-! Finite certificates for the literal ten-vertex block. Every `decide`
below ranges only over Booleans and the explicitly displayed finite slots;
none is an oracle for isomorphism of the growing networks. -/
namespace LinearCFI

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem local_edges_distinct : ∀ l r c i j,
    SameEdge (localEdge l r c i) (localEdge l r c j) → i = j := by decide

theorem local_pendant : ∀ l r c t, LocalAdj l r c 9 t ↔ t = 8 := by decide
theorem local_left_leaf : ∀ r c t, LocalAdj true r c 5 t ↔ t = 4 := by decide
theorem local_right_leaf : ∀ l c t, LocalAdj l true c 7 t ↔ t = 6 := by decide
theorem local_z : ∀ l r c t,
    LocalAdj l r c 8 t ↔ t = 0 ∨ t = 2 ∨ t = 9 := by decide
theorem local_l0 : ∀ l r c t,
    LocalAdj l r c 4 t ↔ t = 0 ∨ t = 1 ∨ (l = true ∧ t = 5) := by decide
theorem local_l1 : ∀ r c t,
    LocalAdj false r c 5 t ↔ t = 2 ∨ t = 3 := by decide
theorem local_r0_even : ∀ l r t,
    LocalAdj l r false 6 t ↔ t = 0 ∨ t = 3 ∨ (r = true ∧ t = 7) := by decide
theorem local_r1_even : ∀ l t,
    LocalAdj l false false 7 t ↔ t = 1 ∨ t = 2 := by decide
theorem local_r0_odd : ∀ l r t,
    LocalAdj l r true 6 t ↔ t = 1 ∨ t = 2 ∨ (r = true ∧ t = 7) := by decide

theorem local_m0_even : ∀ l r t,
    LocalAdj l r false 0 t ↔ t = 4 ∨ t = 8 ∨ t = 6 := by decide
theorem local_m1_even : ∀ l t,
    LocalAdj l false false 1 t ↔ t = 4 ∨ t = 3 ∨ t = 7 := by decide
theorem local_m2_first : ∀ t,
    LocalAdj true false false 2 t ↔ t = 3 ∨ t = 8 ∨ t = 7 := by decide
theorem local_m2_even : ∀ t,
    LocalAdj false false false 2 t ↔ t = 5 ∨ t = 8 ∨ t = 7 := by decide
theorem local_m3_first : ∀ r t,
    LocalAdj true r false 3 t ↔ t = 2 ∨ t = 1 ∨ t = 6 := by decide
theorem local_m3_even : ∀ r t,
    LocalAdj false r false 3 t ↔ t = 5 ∨ t = 1 ∨ t = 6 := by decide

theorem local_common_l0_z : ∀ l r c t,
    LocalAdj l r c 4 t → LocalAdj l r c 8 t → t = 0 := by decide
theorem local_common_l1_z : ∀ r c t,
    LocalAdj false r c 5 t → LocalAdj false r c 8 t → t = 2 := by decide
theorem local_first_triple : ∀ t,
    LocalAdj true false false 1 t → LocalAdj true false false 2 t →
      LocalAdj true false false 6 t → t = 3 := by decide
theorem local_odd_obstruction : ∀ l, ¬ LocalAdj l true true 0 6 := by decide

theorem local_fixed_z_edge : ∀ l r c, LocalAdj l r c 0 8 := by decide
theorem local_fixed_l_edge : ∀ l r c, LocalAdj l r c 0 4 := by decide
theorem local_l1_z_edge : ∀ r c, LocalAdj false r c 2 5 ∧ LocalAdj false r c 2 8 := by decide

theorem perm_preserves_erasure : ∀ l r c d k a b z,
    ValidFlips l r c d k a b z → ∀ s,
      permSlot a b z s ∈ erasedSlots k ↔ s ∈ erasedSlots k := by decide

/-- The entire switch certificate includes actual deletion and suppression.
It does not assume transport of supports or an isomorphism of the blocks. -/
theorem local_card_switch : ∀ l r c d k a b z,
    ValidFlips l r c d k a b z → ∀ u v,
      LocalCardAdj l r c k u v ↔
        LocalCardAdj l r d k (permSlot a b z u) (permSlot a b z v) := by decide

theorem local_card_none : ∀ l r c u v,
    LocalCardAdj l r c 0 u v ↔ LocalAdj l r c u v := by decide

theorem switch_charge_cancel : ∀ a z d,
    d = bxor false (bxor a (bxor (bxor a (bxor z d)) z)) := by decide

theorem connector_slots_switch : ∀ a b z a' b' z', b=a' → ∀ s t : Fin 10,
    ((s=6 ∧ t=4) ∨ (s=7 ∧ t=5)) ↔
      ((permSlot a b z s=6 ∧ permSlot a' b' z' t=4) ∨
        (permSlot a b z s=7 ∧ permSlot a' b' z' t=5)) := by decide

theorem surviving_leaf_slot_fixed : ∀ l r c d k a b z,
    ValidFlips l r c d k a b z → ∀ s,
      (s=9 ∨ (l=true ∧ s=5) ∨ (r=true ∧ s=7)) →
      s ∉ erasedSlots k → permSlot a b z s=s := by decide

theorem local_leaf_parent_nonadjacent : ∀ l r c k,
    k ≠ 0 → (k = 1 → l = true) → (k = 2 → r = true) →
    ∀ u v, u ≠ v → u ∉ erasedSlots k → v ∉ erasedSlots k →
      LocalAdj l r c u (parentSlot k) → LocalAdj l r c (parentSlot k) v →
        ¬ LocalAdj l r c u v := by decide

end LinearCFI
